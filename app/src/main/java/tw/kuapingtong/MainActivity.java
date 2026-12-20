package tw.kuapingtong;

import android.Manifest;
import android.annotation.SuppressLint;
import android.app.Activity;
import android.bluetooth.BluetoothAdapter;
import android.bluetooth.BluetoothDevice;
import android.bluetooth.BluetoothGatt;
import android.bluetooth.BluetoothGattCallback;
import android.bluetooth.BluetoothGattCharacteristic;
import android.bluetooth.BluetoothGattService;
import android.bluetooth.BluetoothManager;
import android.bluetooth.BluetoothProfile;
import android.bluetooth.BluetoothStatusCodes;
import android.bluetooth.le.BluetoothLeScanner;
import android.bluetooth.le.ScanCallback;
import android.bluetooth.le.ScanRecord;
import android.bluetooth.le.ScanResult;
import android.bluetooth.le.ScanSettings;
import android.content.SharedPreferences;
import android.content.pm.PackageManager;
import android.graphics.Typeface;
import android.os.Build;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.os.ParcelUuid;
import android.text.method.ScrollingMovementMethod;
import android.view.Gravity;
import android.view.View;
import android.view.ViewGroup;
import android.widget.AdapterView;
import android.widget.ArrayAdapter;
import android.widget.Button;
import android.widget.EditText;
import android.widget.LinearLayout;
import android.widget.ListView;
import android.widget.Spinner;
import android.widget.TextView;
import android.widget.Toast;

import java.io.ByteArrayOutputStream;
import java.nio.charset.Charset;
import java.nio.charset.CharsetEncoder;
import java.text.SimpleDateFormat;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.Date;
import java.util.List;
import java.util.Locale;
import java.util.UUID;

/**
 * 跨屏通 台灣版：
 * 手機 --(BLE, CH9141 透傳)--> USB 接收器 --(模擬鍵盤)--> 電腦
 *
 * 與原廠 App 唯一的本質差異：送出前把文字編成 Big5(CP950) 而不是 GBK，
 * 這樣台灣版 Windows（系統碼頁 950）才會把位元組解讀成正確的繁體字。
 */
@SuppressLint("MissingPermission")
public class MainActivity extends Activity {

    // ---- 從原廠 App v1.8.1 解析出的通訊協定 ----
    private static final String SERVICE_KEY = "fff0";   // 服務 UUID 含 fff0
    private static final String CHAR_DATA_KEY = "fff2"; // 資料寫入特徵
    private static final String CHAR_CFG_KEY = "fff3";  // 設定特徵
    // 原廠 App 每次連線都會先對 FFF3 寫入這 12 個位元組（最後一個是 byte[3..10] 的總和檢查碼），
    // 內容看起來是把模組串列埠設為 9600 8N1。這裡照樣重現，行為與原廠一致。
    private static final byte[] UART_CFG = {
            6, 0, 9, 0, (byte) 0x80, 0x25, 0, 0, 8, 1, 0, (byte) 0xAE
    };
    private static final int PACKET = 20;           // 預設 MTU 23 -> 每包 20 位元組
    private static final int BLOCK = 100;           // 原廠每 100 位元組為一段
    private static final long BLOCK_GAP_MS = 1500;  // 每段間隔 1.5 秒（接收器要時間「打字」）

    // ---- 目標電腦的系統語言 -> 編碼 ----
    // 接收器是「打位元組」給電腦，電腦用自己的系統碼頁解讀，所以編碼必須和電腦一致。
    private static final String[] ENC_LABELS = {
            "繁體中文 台灣 (Big5)", "日本語 (Shift-JIS)", "한국어 (CP949)", "簡體中文 (GBK)"
    };
    private static final String[][] ENC_NAMES = {
            {"x-windows-950", "Big5"},
            {"windows-31j", "MS932", "Shift_JIS"},
            {"x-windows-949", "EUC-KR"},
            {"GBK", "GB18030"}
    };
    private static final String[] ENC_TEST = {
            "好天氣，臺灣！許功蓋 ABC123",
            "今日は天気がいいですね。ｱｲｳ ABC123",
            "오늘 날씨가 좋네요. ABC123",
            "今天天气很好 ABC123"
    };

    private final Handler handler = new Handler(Looper.getMainLooper());
    private final Runnable stopScanTask = this::stopScan;
    private final Runnable startBlockTask = this::startBlock;

    // UI
    private TextView statusView;
    private TextView logView;
    private EditText input;
    private Spinner encSpinner;
    private Button scanBtn;
    private Button disconnectBtn;
    private Button sendBtn;
    private ArrayAdapter<String> listAdapter;
    private final List<String> labels = new ArrayList<>();
    private final List<Item> items = new ArrayList<>();

    private static final class Item {
        BluetoothDevice dev;
        String name;
        int rssi;
        boolean likely; // 名稱含 CH9141 或廣播 FFF0 服務
    }

    // BLE
    private BluetoothLeScanner scanner;
    private boolean scanning = false;
    private BluetoothGatt gatt;
    private BluetoothGattCharacteristic dataChar;
    private BluetoothGattCharacteristic cfgChar;
    private boolean ready = false;

    // 傳送狀態
    private boolean sending = false;
    private List<byte[]> blocks;
    private int blockIndex;
    private ArrayDeque<byte[]> packets;
    private byte[] currentPacket;
    private int retries;

    // ------------------------------------------------------------------ UI

    private int dp(int v) {
        return Math.round(v * getResources().getDisplayMetrics().density);
    }

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        buildUi();
        setStatus("尚未連線");
        sendBtn.setEnabled(false);
        disconnectBtn.setEnabled(false);
        log("就緒。先按「掃描裝置」，再點選你的跨屏通。");
    }

    private void buildUi() {
        LinearLayout root = new LinearLayout(this);
        root.setOrientation(LinearLayout.VERTICAL);
        root.setPadding(dp(16), dp(12), dp(16), dp(12));

        statusView = new TextView(this);
        statusView.setTextSize(16);
        statusView.setTypeface(Typeface.DEFAULT_BOLD);
        root.addView(statusView, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        LinearLayout row1 = new LinearLayout(this);
        scanBtn = new Button(this);
        scanBtn.setText("掃描裝置");
        scanBtn.setOnClickListener(v -> onScanClicked());
        disconnectBtn = new Button(this);
        disconnectBtn.setText("中斷連線");
        disconnectBtn.setOnClickListener(v -> disconnect("已中斷連線"));
        row1.addView(scanBtn, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        row1.addView(disconnectBtn, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        root.addView(row1);

        ListView deviceList = new ListView(this);
        listAdapter = new ArrayAdapter<>(this, android.R.layout.simple_list_item_1, labels);
        deviceList.setAdapter(listAdapter);
        deviceList.setOnItemClickListener((parent, view, pos, id) -> {
            if (pos >= 0 && pos < items.size()) {
                connect(items.get(pos));
            }
        });
        root.addView(deviceList, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(150)));

        input = new EditText(this);
        input.setHint("輸入要送到電腦的文字");
        input.setMinLines(3);
        input.setGravity(Gravity.TOP | Gravity.START);
        root.addView(input, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        TextView encLabel = new TextView(this);
        encLabel.setText("目標電腦的系統語言（要與電腦一致）：");
        root.addView(encLabel);
        encSpinner = new Spinner(this);
        ArrayAdapter<String> encAdapter =
                new ArrayAdapter<>(this, android.R.layout.simple_spinner_item, ENC_LABELS);
        encAdapter.setDropDownViewResource(android.R.layout.simple_spinner_dropdown_item);
        encSpinner.setAdapter(encAdapter);
        final SharedPreferences prefs = getSharedPreferences("kptw", MODE_PRIVATE);
        encSpinner.setSelection(Math.min(prefs.getInt("enc", 0), ENC_LABELS.length - 1));
        encSpinner.setOnItemSelectedListener(new AdapterView.OnItemSelectedListener() {
            @Override
            public void onItemSelected(AdapterView<?> parent, View view, int position, long id) {
                prefs.edit().putInt("enc", position).apply();
            }

            @Override
            public void onNothingSelected(AdapterView<?> parent) {
            }
        });
        root.addView(encSpinner);

        LinearLayout row2 = new LinearLayout(this);
        Button testBtn = new Button(this);
        testBtn.setText("填入測試文字");
        testBtn.setOnClickListener(v -> input.setText(ENC_TEST[encSpinner.getSelectedItemPosition()]));
        sendBtn = new Button(this);
        sendBtn.setText("送出");
        sendBtn.setOnClickListener(v -> onSendClicked());
        row2.addView(testBtn, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        row2.addView(sendBtn, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        root.addView(row2);

        logView = new TextView(this);
        logView.setTextSize(12);
        logView.setMovementMethod(new ScrollingMovementMethod());
        root.addView(logView, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f));

        setContentView(root);
    }

    private void setStatus(String s) {
        statusView.setText(s);
    }

    private void log(String s) {
        String line = new SimpleDateFormat("HH:mm:ss", Locale.US).format(new Date()) + "  " + s + "\n";
        String all = logView.getText().toString() + line;
        if (all.length() > 4000) {
            all = all.substring(all.length() - 4000);
        }
        logView.setText(all);
        logView.post(() -> {
            if (logView.getLayout() != null) {
                int y = logView.getLayout().getLineTop(logView.getLineCount()) - logView.getHeight();
                logView.scrollTo(0, Math.max(y, 0));
            }
        });
    }

    private void toast(String s) {
        Toast.makeText(this, s, Toast.LENGTH_SHORT).show();
    }

    // ------------------------------------------------------------ 權限與掃描

    private String[] requiredPermissions() {
        if (Build.VERSION.SDK_INT >= 31) {
            return new String[]{Manifest.permission.BLUETOOTH_SCAN, Manifest.permission.BLUETOOTH_CONNECT};
        }
        return new String[]{Manifest.permission.ACCESS_FINE_LOCATION};
    }

    private boolean hasPermissions() {
        for (String p : requiredPermissions()) {
            if (checkSelfPermission(p) != PackageManager.PERMISSION_GRANTED) {
                return false;
            }
        }
        return true;
    }

    private void onScanClicked() {
        if (!hasPermissions()) {
            requestPermissions(requiredPermissions(), 1);
            return;
        }
        startScan();
    }

    @Override
    public void onRequestPermissionsResult(int requestCode, String[] permissions, int[] grantResults) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults);
        if (requestCode == 1 && hasPermissions()) {
            startScan();
        } else if (requestCode == 1) {
            toast("需要藍牙權限才能掃描");
        }
    }

    private void startScan() {
        BluetoothManager bm = (BluetoothManager) getSystemService(BLUETOOTH_SERVICE);
        BluetoothAdapter adapter = bm == null ? null : bm.getAdapter();
        if (adapter == null || !adapter.isEnabled()) {
            toast("請先開啟手機藍牙");
            return;
        }
        scanner = adapter.getBluetoothLeScanner();
        if (scanner == null) {
            toast("無法取得藍牙掃描器");
            return;
        }
        stopScan();
        labels.clear();
        items.clear();
        listAdapter.notifyDataSetChanged();
        try {
            ScanSettings settings = new ScanSettings.Builder()
                    .setScanMode(ScanSettings.SCAN_MODE_LOW_LATENCY)
                    .build();
            scanner.startScan(null, settings, scanCallback);
            scanning = true;
            setStatus("掃描中…（10 秒）");
            log("開始掃描，★ 表示可能是跨屏通（Android 11 以下需開啟「定位」）");
            handler.removeCallbacks(stopScanTask);
            handler.postDelayed(stopScanTask, 10000);
        } catch (RuntimeException e) {
            log("掃描失敗：" + e.getMessage());
        }
    }

    private void stopScan() {
        if (scanning && scanner != null) {
            try {
                scanner.stopScan(scanCallback);
            } catch (RuntimeException ignored) {
            }
        }
        if (scanning && gatt == null) {
            setStatus("掃描結束，點選裝置連線");
        }
        scanning = false;
    }

    private final ScanCallback scanCallback = new ScanCallback() {
        @Override
        public void onScanResult(int callbackType, ScanResult result) {
            BluetoothDevice d = result.getDevice();
            ScanRecord rec = result.getScanRecord();
            // CH9141 常把名稱放在「掃描回應」封包裡，device.getName() 常常是 null，
            // 所以優先從廣播內容取名稱。
            String name = rec != null ? rec.getDeviceName() : null;
            if (name == null || name.isEmpty()) {
                name = d.getName();
            }
            boolean hasSvc = false;
            if (rec != null && rec.getServiceUuids() != null) {
                for (ParcelUuid u : rec.getServiceUuids()) {
                    if (u.getUuid().toString().toLowerCase(Locale.US).contains(SERVICE_KEY)) {
                        hasSvc = true;
                    }
                }
            }
            Item it = null;
            for (Item x : items) {
                if (x.dev.getAddress().equals(d.getAddress())) {
                    it = x;
                    break;
                }
            }
            if (it == null) {
                it = new Item();
                it.dev = d;
                items.add(it);
            }
            if (name != null && !name.isEmpty()) {
                it.name = name;
            }
            it.rssi = result.getRssi();
            it.likely = it.likely || hasSvc
                    || (it.name != null && it.name.toUpperCase(Locale.US).contains("CH9141"));
            refreshList();
        }

        @Override
        public void onScanFailed(int errorCode) {
            log("掃描失敗，錯誤碼 " + errorCode);
        }
    };

    private void refreshList() {
        Collections.sort(items, new Comparator<Item>() {
            @Override
            public int compare(Item a, Item b) {
                if (a.likely != b.likely) {
                    return a.likely ? -1 : 1;
                }
                boolean an = a.name != null, bn = b.name != null;
                if (an != bn) {
                    return an ? -1 : 1;
                }
                return b.rssi - a.rssi;
            }
        });
        labels.clear();
        for (Item it : items) {
            labels.add((it.likely ? "★ " : "")
                    + (it.name == null ? "(無名稱)" : it.name)
                    + "\n" + it.dev.getAddress() + "   " + it.rssi + " dBm");
        }
        listAdapter.notifyDataSetChanged();
    }

    // ------------------------------------------------------------------ 連線

    private void connect(Item item) {
        BluetoothDevice device = item.dev;
        stopScan();
        closeGatt();
        ready = false;
        sendBtn.setEnabled(false);
        setStatus("連線中…");
        log("連線到 " + (item.name == null ? "" : item.name + " ") + device.getAddress());
        gatt = device.connectGatt(this, false, gattCallback, BluetoothDevice.TRANSPORT_LE);
        disconnectBtn.setEnabled(true);
    }

    private void closeGatt() {
        handler.removeCallbacksAndMessages(null);
        if (gatt != null) {
            try {
                gatt.close();
            } catch (RuntimeException ignored) {
            }
            gatt = null;
        }
        dataChar = null;
        cfgChar = null;
    }

    private void disconnect(String msg) {
        if (sending) {
            finishSend(false);
        }
        closeGatt();
        ready = false;
        sendBtn.setEnabled(false);
        disconnectBtn.setEnabled(false);
        setStatus(msg);
        log(msg);
    }

    private final BluetoothGattCallback gattCallback = new BluetoothGattCallback() {
        @Override
        public void onConnectionStateChange(BluetoothGatt g, int status, int newState) {
            handler.post(() -> {
                if (g != gatt) {
                    return;
                }
                if (newState == BluetoothProfile.STATE_CONNECTED) {
                    log("已連線，探索服務…");
                    g.discoverServices();
                } else if (newState == BluetoothProfile.STATE_DISCONNECTED) {
                    disconnect("連線中斷（狀態 " + status + "）");
                }
            });
        }

        @Override
        public void onServicesDiscovered(BluetoothGatt g, int status) {
            handler.post(() -> {
                if (g != gatt) {
                    return;
                }
                onServices(g, status);
            });
        }

        @Override
        public void onCharacteristicWrite(BluetoothGatt g, BluetoothGattCharacteristic ch, int status) {
            final UUID uuid = ch.getUuid();
            handler.post(() -> {
                if (g != gatt) {
                    return;
                }
                onWriteDone(uuid, status);
            });
        }
    };

    private void onServices(BluetoothGatt g, int status) {
        dataChar = null;
        cfgChar = null;
        for (BluetoothGattService s : g.getServices()) {
            if (!s.getUuid().toString().toLowerCase(Locale.US).contains(SERVICE_KEY)) {
                continue;
            }
            for (BluetoothGattCharacteristic c : s.getCharacteristics()) {
                String u = c.getUuid().toString().toLowerCase(Locale.US);
                if (u.contains(CHAR_CFG_KEY)) {
                    cfgChar = c;
                }
                if (u.contains(CHAR_DATA_KEY)) {
                    dataChar = c;
                }
            }
        }
        if (dataChar == null) {
            setStatus("找不到 FFF2 資料特徵");
            log("這個裝置沒有 FFF0/FFF2 服務，可能不是跨屏通接收器");
            return;
        }
        dataChar.setWriteType(BluetoothGattCharacteristic.WRITE_TYPE_DEFAULT);
        try {
            g.requestConnectionPriority(BluetoothGatt.CONNECTION_PRIORITY_HIGH);
        } catch (RuntimeException ignored) {
        }
        log("找到 FFF2" + (cfgChar != null ? "、FFF3" : "（無 FFF3）"));
        if (cfgChar != null) {
            handler.postDelayed(() -> {
                if (!rawWrite(cfgChar, UART_CFG)) {
                    markReady();
                }
            }, 500);
            handler.postDelayed(this::markReady, 3000); // 保險：3 秒後不論如何都可傳送
        } else {
            markReady();
        }
    }

    private void markReady() {
        if (ready || gatt == null || dataChar == null) {
            return;
        }
        ready = true;
        sendBtn.setEnabled(!sending);
        setStatus("已連線，可以傳送");
        log("準備完成");
    }

    // ------------------------------------------------------------------ 編碼

    private static Charset charsetAt(int index) {
        for (String n : ENC_NAMES[index]) {
            try {
                return Charset.forName(n);
            } catch (RuntimeException ignored) {
            }
        }
        throw new IllegalStateException("此手機不支援 " + ENC_LABELS[index] + " 編碼");
    }

    private static final class Encoded {
        final List<byte[]> blocks = new ArrayList<>();
        int replaced = 0;
        int totalBytes = 0;
    }

    /** 逐字編碼，每段不超過 BLOCK 位元組且不會把一個中文字切成兩半。 */
    private static Encoded encode(String text, Charset cs) {
        Encoded out = new Encoded();
        CharsetEncoder enc = cs.newEncoder();
        text = text.replace("\r\n", "\n").replace('\r', '\n');
        ByteArrayOutputStream cur = new ByteArrayOutputStream();
        int i = 0;
        while (i < text.length()) {
            int cp = text.codePointAt(i);
            i += Character.charCount(cp);
            byte[] b;
            if (cp == '\n') {
                b = new byte[]{0x0D}; // 與原廠一致：換行改成 Enter(0x0D)
            } else {
                String s = new String(Character.toChars(cp));
                if (enc.canEncode(s)) {
                    b = s.getBytes(cs);
                } else {
                    b = new byte[]{'?'};
                    out.replaced++;
                }
            }
            if (cur.size() > 0 && cur.size() + b.length > BLOCK) {
                out.blocks.add(cur.toByteArray());
                cur.reset();
            }
            cur.write(b, 0, b.length);
            out.totalBytes += b.length;
        }
        if (cur.size() > 0) {
            out.blocks.add(cur.toByteArray());
        }
        return out;
    }

    private static String hex(byte[] b, int max) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < b.length && i < max; i++) {
            sb.append(String.format(Locale.US, "%02x ", b[i] & 0xff));
        }
        return sb.toString().trim() + (b.length > max ? " …" : "");
    }

    // ------------------------------------------------------------------ 傳送

    private void onSendClicked() {
        if (!ready || gatt == null || dataChar == null) {
            toast("尚未連線");
            return;
        }
        if (sending) {
            return;
        }
        String text = input.getText().toString();
        if (text.isEmpty()) {
            return;
        }
        Charset cs;
        try {
            cs = charsetAt(encSpinner.getSelectedItemPosition());
        } catch (RuntimeException e) {
            toast(e.getMessage());
            return;
        }
        Encoded r = encode(text, cs);
        if (r.replaced > 0) {
            log("有 " + r.replaced + " 個字無法用 " + cs.name() + " 表示，已改成 ?");
        }
        log("編碼 " + cs.name() + "，共 " + r.totalBytes + " 位元組，" + r.blocks.size() + " 段");
        if (!r.blocks.isEmpty()) {
            log("前幾個位元組：" + hex(r.blocks.get(0), 12));
        }
        blocks = r.blocks;
        blockIndex = 0;
        sending = true;
        sendBtn.setEnabled(false);
        startBlock();
    }

    private void startBlock() {
        if (!sending) {
            return;
        }
        if (blockIndex >= blocks.size()) {
            finishSend(true);
            return;
        }
        byte[] blk = blocks.get(blockIndex);
        packets = new ArrayDeque<>();
        for (int o = 0; o < blk.length; o += PACKET) {
            packets.add(Arrays.copyOfRange(blk, o, Math.min(o + PACKET, blk.length)));
        }
        setStatus("傳送中 " + (blockIndex + 1) + "/" + blocks.size());
        writeNextPacket();
    }

    private void writeNextPacket() {
        if (!sending || packets == null) {
            return;
        }
        currentPacket = packets.poll();
        if (currentPacket == null) {
            blockIndex++;
            if (blockIndex >= blocks.size()) {
                finishSend(true);
            } else {
                handler.postDelayed(startBlockTask, BLOCK_GAP_MS);
            }
            return;
        }
        retries = 0;
        tryWriteCurrent();
    }

    private void tryWriteCurrent() {
        if (!sending || currentPacket == null) {
            return;
        }
        if (!rawWrite(dataChar, currentPacket)) {
            if (++retries > 5) {
                log("寫入失敗");
                finishSend(false);
            } else {
                handler.postDelayed(this::tryWriteCurrent, 100);
            }
        }
    }

    private void onWriteDone(UUID uuid, int status) {
        if (cfgChar != null && uuid.equals(cfgChar.getUuid())) {
            markReady();
            return;
        }
        if (!sending) {
            return;
        }
        if (status != BluetoothGatt.GATT_SUCCESS) {
            log("寫入失敗，狀態 " + status);
            finishSend(false);
            return;
        }
        writeNextPacket();
    }

    private void finishSend(boolean ok) {
        sending = false;
        packets = null;
        currentPacket = null;
        handler.removeCallbacks(startBlockTask);
        sendBtn.setEnabled(ready);
        if (ok) {
            setStatus("傳送完成");
            log("傳送完成");
            input.setText("");
        } else {
            setStatus("傳送失敗");
        }
    }

    @SuppressWarnings("deprecation")
    private boolean rawWrite(BluetoothGattCharacteristic ch, byte[] value) {
        if (gatt == null || ch == null) {
            return false;
        }
        try {
            if (Build.VERSION.SDK_INT >= 33) {
                return gatt.writeCharacteristic(ch, value,
                        BluetoothGattCharacteristic.WRITE_TYPE_DEFAULT) == BluetoothStatusCodes.SUCCESS;
            }
            ch.setValue(value);
            ch.setWriteType(BluetoothGattCharacteristic.WRITE_TYPE_DEFAULT);
            return gatt.writeCharacteristic(ch);
        } catch (RuntimeException e) {
            log("寫入例外：" + e.getMessage());
            return false;
        }
    }

    @Override
    protected void onDestroy() {
        stopScan();
        closeGatt();
        super.onDestroy();
    }
}
