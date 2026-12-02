// Solver N-Queens kasus Normal v6, varian CEPAT: simetri 8 arah dengan wakil "jarak sudut terbesar" (sama dengan v4),
// ditambah "blok K baris terakhir" (sama dengan v5): begitu tinggal K baris kosong, semua K! cara mengisinya disaring
// sekaligus dengan operasi bit (mask permutasi), tanpa percabangan per percobaan. K = 5 untuk N = 10..12, K = 4 untuk
// N = 9, dan K = 2 untuk N lain (= dua baris terakhir tanpa cabang, persis v4). Perubahan dari v5: lihat "PERUBAHAN v6".
#include "nqueens.h"

// IDE SIMETRI (sama dengan v3/v4). Setiap solusi punya 8 bayangan (diputar 0/90/180/270 derajat, masing-masing bisa
// dicerminkan), dan semuanya juga solusi. Pencarian hanya mencari SATU wakil dari setiap kelompok bayangan, lalu
// menuliskan semua bayangan wakil itu. Setiap tepi papan memuat tepat satu ratu. "Jarak sudut" ratu tepi = jarak ke
// sudut terdekat di tepi itu (ratu baris 0 di kolom a -> min(a, n-1-a); begitu juga untuk baris n-1, kolom 0, kolom n-1).
// WAKIL = bayangan yang ratu baris 0-nya punya jarak sudut TERBESAR di antara keempat tepi, dengan a <= n-1-a; kalau
// seri, yang terkecil secara leksikografis. Akibatnya, untuk wakil dengan ratu baris 0 di kolom A:
//   - ratu kolom 0 dan kolom n-1 dilarang di baris A+1..n-2-A;
//   - ratu baris n-1 hanya boleh di kolom 0..A atau n-1-A..n-1 ("zona"). Setiap simpul memastikan zona masih punya sel aman.
// N ganjil dan A = kolom tengah: ratu baris 1 cukup dicari di kolom 0..A-1 (cermin kiri-kanan diputuskan di baris 1).
//
// IDE BLOK (baru di v5). Pencarian v4 menghabiskan waktunya untuk salah-tebak cabang prosesor: di baris bawah setiap
// simpul hanya punya 1-2 calon, dan setiap cek "buntu?" sulit ditebak. v5 berhenti bercabang K baris sebelum akhir.
// Saat ratu baris N-K-1 dipasang, tersisa tepat K kolom kosong c_0 < c_1 < ... < c_{K-1} untuk K baris terakhir.
// Setiap cara mengisinya adalah PERMUTASI s: baris N-K+j mendapat kolom c_{s(j)}. Ada K! permutasi (K = 5: 120), diberi
// nomor 0..K!-1, dan himpunan permutasi disimpan sebagai mask bit (bit s = 1 berarti permutasi s masih mungkin).
// Permutasi s menghasilkan papan sah kalau:
//   (a) K ratu blok tidak saling serang diagonal. Ini hanya bergantung pada JARAK antarkolom di C, jadi diambil dari
//       tabel self[] yang dibuat sekali di awal panggilan;
//   (b) setiap ratu blok tidak diserang ratu di atasnya dan tidak melanggar syarat wakil. Untuk kolom c_x, "profil" =
//       K bit, bit j = 1 kalau sel (N-K+j, c_x) terlarang. Permutasi yang menaruh kolom c_x di baris aman diambil dari
//       tabel U[x][baris aman].
// Mask akhir = self[..] AND U[0][..] AND ... AND U[K-1][..]. Setiap bit 1 yang tersisa adalah satu papan penuh yang lolos
// syarat wakil, dan diteruskan ke daun(). Semua ini operasi bit dengan jumlah langkah tetap (tanpa cabang).
// Tabel (self, U, perm, T) dibuat saat program berjalan, di awal setiap panggilan, dari aturan permutasi dan arah serangan
// saja: tidak ada penempatan ratu yang disimpan atau dihitung saat compile.
//
// PERUBAHAN v6 (diukur di catatan/uji-normal-v6, rencana di catatan/rencana-normal-v6.md):
//   1. Z: satu angka 64-bit, K bit per kolom: bit K*c+j = 1 kalau sel (N-K+j, c) di blok diserang diagonal oleh ratu yang
//      sudah dipasang. Setiap ratu baru di (r, c) cukup menambah Z |= T[r][c] (tabel kecil). Di blok, profil kolom c_x
//      = K bit Z mulai bit K*c_x (satu geseran). v5 menghitungnya dari ka dan ki dengan tiga geseran dan tabel rev.
//   2. self[] disimpan hanya untuk himpunan yang kolom terkecilnya 0 (N = 12: 330 entri, bukan 792) dan dibaca dengan C
//      yang digeser ke kolom terkecilnya. Tabel jadi 32 KB, bukan 64 KB, dan lebih cepat dibuat.
//   3. Keluaran: vector<int> dibuat langsung dari jalur lewat iterator BacaJalur (tanpa array sementara di stack).
//   4. daun: cermin atas-bawah dengan tukar berpasangan, dan Q tanpa perkalian per baris.
//   5. K = 5 juga untuk N = 10 (v5: 4) dan K = 4 untuk N = 9 (v5: 2), karena blok sekarang lebih murah.
//
// PENYIMPANAN SEMENTARA. Kolom ratu baris 0..n-1 disimpan di satu angka 64-bit `jalur`, 4 bit per baris, baris 0 di bagian
// paling kiri (contoh n = 4, kolom 1,3,0,2 -> 0x1302), jadi urutan leksikografis = urutan angka.
//
// TEMPLATE. N (ukuran papan), A (kolom ratu baris 0), K (banyak baris blok), dan R (baris yang sedang diisi) dijadikan
// parameter template, jadi compiler membuat salinan fungsi dengan semua mask dan geseran sebagai konstanta (hasilnya loop
// bersarang tanpa rekursi). Tidak ada yang dicari saat compile: template hanya menyalin kode.
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// Iterator yang membaca jalur t baris demi baris: *it = kolom ratu baris r (4 bit, baris 0 paling kiri). Dengan ini
// vector<int> dibuat langsung dari t: satu alokasi, lalu N angka ditulis langsung ke memori vector (tanpa array sementara).
template <int N>
struct BacaJalur {
  typedef std::random_access_iterator_tag iterator_category;
  typedef int value_type;
  typedef std::ptrdiff_t difference_type;
  typedef const int* pointer;
  typedef int reference;
  u64 t;
  int r;
  int operator*() const { return (int)((t >> (4 * (N - 1 - r))) & 15u); }
  BacaJalur& operator++() { ++r; return *this; }
  difference_type operator-(const BacaJalur& o) const { return r - o.r; }
  bool operator==(const BacaJalur& o) const { return r == o.r; }
  bool operator!=(const BacaJalur& o) const { return r != o.r; }
};

// Menambahkan satu solusi (dalam bentuk jalur) ke hasil sebagai vector<int> berisi tepat N angka.
// noinline: dipanggil dari 8 tempat di daun(); kode pembuatan vector cukup ada sekali.
template <int N>
__attribute__((noinline)) void keluarkan(Hasil* hasil, u64 t) {
  hasil->emplace_back(BacaJalur<N>{t, 0}, BacaJalur<N>{t, N});
}

// Membalik urutan baris jalur: baris r menjadi baris N-1-r (cermin atas-bawah). Ke-16 kelompok 4 bit dibalik dengan
// tukar berpasangan (4 bit dalam byte, byte, 16 bit, 32 bit), lalu digeser supaya N baris kembali di bagian kanan.
template <int N>
u64 balikBaris(u64 P) {
  P = ((P >> 4) & 0x0F0F0F0F0F0F0F0Full) | ((P & 0x0F0F0F0F0F0F0F0Full) << 4);
  P = ((P >> 8) & 0x00FF00FF00FF00FFull) | ((P & 0x00FF00FF00FF00FFull) << 8);
  P = ((P >> 16) & 0x0000FFFF0000FFFFull) | ((P & 0x0000FFFF0000FFFFull) << 16);
  P = (P >> 32) | (P << 32);
  return P >> (64 - 4 * N);
}

// ---- ANTARMUKA SARING (dipakai ulang oleh solver Holes; sama dengan v3/v4) --------------------------------------------
// Mesin ini membangkitkan semua solusi papan kosong. Setiap bayangan yang sudah jadi dilewatkan ke S::boleh() dulu dan
// hanya ditulis kalau hasilnya true. S adalah tipe (tanpa objek) dengan tiga anggota:
//   typedef ... Data;                         data yang dibawa pencarian sebagai satu pointer (tanpa salinan)
//   static Hasil* tujuan(Data* d);            vector tujuan solusi
//   static bool boleh(const Data* d, u64 t);  true = bayangan t (format jalur) boleh ditulis
// Normal: Data = Hasil itu sendiri dan boleh() selalu true, jadi compiler membuang pengecekannya.
struct SaringNormal {
  typedef Hasil Data;
  static Hasil* tujuan(Data* d) { return d; }
  static bool boleh(const Data*, u64) { return true; }
};

// Dipanggil untuk setiap papan penuh P yang lolos syarat wakil di pencarian (sama persis dengan v4). Kalau ada bayangan
// lain yang ratu baris 0-nya juga di kolom A dan lebih kecil, P bukan wakil (bayangan itu sendiri ditemukan pencarian) dan
// dilewati. Selain itu semua bayangan yang berbeda dilewatkan ke saring dan ditulis.
// noinline: kalau disalin ke pencarian, kodenya membengkak dan setiap simpul lebih lambat.
template <int N, class S>
__attribute__((noinline)) void daun(typename S::Data* data, u64 P) {
  const int atas = 4 * (N - 1);                   // posisi 4 bit milik baris 0
  u64 a = P >> atas;                              // kolom ratu baris 0
  u64 K = 0;                                      // angka N-1 di setiap baris: N-1-x untuk semua baris = K - P
  for (int r = 0; r < N; ++r) K = (K << 4) | (u64)(N - 1);
  u64 Q = 0;                                      // Q = "baris ratu di kolom c" untuk c = 0..N-1 (P dibaca per kolom)
  const u64 P4 = P << 2;                          // 4 x kolom baris r = bit 4(N-1-r) .. +5 dari P4 (baris 0 tidak perlu)
  for (int r = 1; r < N; ++r) {                   // baris 0 menyumbang angka 0
    u64 c4 = (P4 >> (4 * (N - 1 - r))) & 60u;    // 4 x kolom ratu baris r
    Q |= ((u64)r << (4 * (N - 1))) >> c4;         // angka r di posisi kolom itu
  }
  u64 V = balikBaris<N>(P), W = balikBaris<N>(Q);
  u64 H = K - P;        // cermin kiri-kanan: kolom c -> N-1-c (tidak ada pinjaman karena tiap 4 bit <= N-1)
  u64 R180 = K - V;     // putar 180 derajat = cermin atas-bawah lalu kiri-kanan
  u64 T = Q;            // cermin diagonal utama: (r, c) -> (c, r)
  u64 R90 = K - Q;      // putar 90 derajat searah jarum jam: (r, c) -> (c, N-1-r)
  u64 R270 = W;         // putar 270 derajat: (r, c) -> (N-1-c, r)
  u64 AT = K - W;       // cermin diagonal kedua: (r, c) -> (N-1-c, N-1-r)
  // Seri: bayangan yang ratu baris 0-nya juga di kolom A memenuhi syarat wakil yang sama. H hanya bisa seri kalau A
  // kolom tengah (N ganjil); pencarian sudah menjamin P < H di kasus itu, cek H tetap ada sebagai pengaman.
  if ((H >> atas) == a && H < P) return;
  if ((V >> atas) == a && V < P) return;
  if ((R180 >> atas) == a && R180 < P) return;
  if ((T >> atas) == a && T < P) return;
  if ((R90 >> atas) == a && R90 < P) return;
  if ((R270 >> atas) == a && R270 < P) return;
  if ((AT >> atas) == a && AT < P) return;
  // Banyak bayangan berbeda: 2 kalau P tetap sama setelah diputar 90 derajat, 4 kalau sama setelah diputar 180, selain
  // itu 8 (tidak ada solusi yang sama dengan cerminnya).
  Hasil* hasil = S::tujuan(data);
  if (S::boleh(data, P)) keluarkan<N>(hasil, P);
  if (S::boleh(data, H)) keluarkan<N>(hasil, H);
  if (R90 == P) return;
  if (S::boleh(data, T)) keluarkan<N>(hasil, T);
  if (S::boleh(data, R90)) keluarkan<N>(hasil, R90);
  if (R180 == P) return;
  if (S::boleh(data, R180)) keluarkan<N>(hasil, R180);
  if (S::boleh(data, V)) keluarkan<N>(hasil, V);
  if (S::boleh(data, R270)) keluarkan<N>(hasil, R270);
  if (S::boleh(data, AT)) keluarkan<N>(hasil, AT);
}

// ---- MASK PERMUTASI DAN TABEL BLOK ------------------------------------------------------------------------------------
constexpr int faktorial(int k) { return k <= 1 ? 1 : k * faktorial(k - 1); }

// Himpunan permutasi K indeks, 1 bit per permutasi, dalam W kata 64-bit (K = 4: 24 bit, 1 kata; K = 5: 120 bit, 2 kata).
// Semua loop di bawah punya batas konstanta W, jadi compiler membukanya dan isi mask tetap di register.
template <int K>
struct Mask {
  static constexpr int W = (faktorial(K) + 63) / 64;
  u64 w[W];
  void kosongkan() { for (int i = 0; i < W; ++i) w[i] = 0; }
  void pasang(int s) { w[s >> 6] |= 1ull << (s & 63); }
  void dan(const Mask& o) { for (int i = 0; i < W; ++i) w[i] &= o.w[i]; }
  void atau(const Mask& o) { for (int i = 0; i < W; ++i) w[i] |= o.w[i]; }
  void danBukan(const Mask& o) { for (int i = 0; i < W; ++i) w[i] &= ~o.w[i]; }
  bool ada() const { u64 t = 0; for (int i = 0; i < W; ++i) t |= w[i]; return t != 0; }
};

// Tabel blok untuk papan N x N dan K baris terakhir. Dibuat sekali per panggilan (di stack), sekitar 38 KB untuk N = 12.
template <int N, int K>
struct Tabel {
  static constexpr int F = faktorial(K);          // banyak permutasi
  static constexpr int V = 1 << K;                // banyak himpunan baris
  unsigned char perm[F][K];      // perm[s][j] = indeks kolom (0..K-1) untuk baris blok j pada permutasi s
  Mask<K> U[K][V];               // U[x][v] = permutasi yang menaruh indeks x di salah satu baris yang bit-nya 1 di v
  u64 T[N - K][N];               // T[r][c] = sel blok yang diserang diagonal oleh ratu (r, c): bit K*c'+j = sel (N-K+j, c')
  Mask<K> self[1 << (N - 1)];    // self[C >> (c0+1)] = permutasi tanpa serangan antar-ratu blok; C = K kolom kosong, c0 = kolom terkecil
  Mask<K> D[K][K][K + 1];        // D[x][y][d] = permutasi dengan indeks x dan y di baris berjarak d (hanya saat bangun)

  void bangun() {
    // 1. Daftar permutasi dalam urutan leksikografis (0,1,..,K-1 lebih dulu). Permutasi berikutnya: cari i terbesar
    //    dengan urut[i] < urut[i+1], tukar urut[i] dengan elemen paling kanan yang lebih besar darinya, lalu balik
    //    urut[i+1..K-1].
    int urut[K];
    for (int i = 0; i < K; ++i) urut[i] = i;
    for (int s = 0; s < F; ++s) {
      for (int j = 0; j < K; ++j) perm[s][j] = (unsigned char)urut[j];
      int i = K - 2;
      while (i >= 0 && urut[i] > urut[i + 1]) --i;
      if (i < 0) break;                             // permutasi terakhir (K-1,...,1,0)
      int j = K - 1;
      while (urut[j] < urut[i]) --j;
      int t = urut[i]; urut[i] = urut[j]; urut[j] = t;
      for (int p = i + 1, q = K - 1; p < q; ++p, --q) { t = urut[p]; urut[p] = urut[q]; urut[q] = t; }
    }
    // 2. P[x][j] = permutasi yang menaruh indeks x di baris j; U[x][v] = gabungan P[x][j] untuk semua j di v
    //    (dihitung dari v tanpa bit terendahnya, jadi setiap entri cukup satu OR).
    Mask<K> P[K][K];
    for (int x = 0; x < K; ++x)
      for (int j = 0; j < K; ++j) P[x][j].kosongkan();
    for (int s = 0; s < F; ++s)
      for (int j = 0; j < K; ++j) P[perm[s][j]][j].pasang(s);
    for (int x = 0; x < K; ++x) {
      U[x][0].kosongkan();
      for (int v = 1; v < V; ++v) {
        U[x][v] = U[x][v & (v - 1)];
        U[x][v].atau(P[x][__builtin_ctz(v)]);
      }
    }
    // 3. T[r][c]. Ratu (r, c) menyerang sel blok (N-K+j, c+d) dan (N-K+j, c-d) dengan d = N-K+j-r (jarak baris).
    //    kanan = semua sel kanan-bawah untuk ratu di kolom 0, kiri = semua sel kiri-bawah untuk ratu di kolom N-1.
    //    Ratu di kolom c: kanan digeser c kolom ke kanan (sel yang keluar papan dibuang dengan papanZ), kiri digeser
    //    N-1-c kolom ke kiri (sel di kolom < 0 jatuh sendiri). Satu kolom = K bit.
    constexpr u64 papanZ = (K * N >= 64) ? ~0ull : ((1ull << (K * N)) - 1);
    for (int r = 0; r < N - K; ++r) {
      u64 kanan = 0, kiri = 0;
      for (int j = 0; j < K; ++j) {
        int d = N - K + j - r;
        if (d < N) kanan |= 1ull << (K * d + j);
        if (N - 1 - d >= 0) kiri |= 1ull << (K * (N - 1 - d) + j);
      }
      for (int c = 0; c < N; ++c) T[r][c] = ((kanan << (K * c)) & papanZ) | (kiri >> (K * (N - 1 - c)));
    }
    // 4. D[x][y][d] (x < y) = permutasi yang menaruh indeks x dan y di dua baris berjarak d: x di baris j dan y di baris
    //    j+d, atau sebaliknya (gabungan irisan mask P). Ratu kolom c_x dan c_y saling serang diagonal tepat kalau jarak
    //    barisnya = c_y - c_x. D[x][y][0] dan D[x][y][K] kosong (selisih kolom >= K tidak pernah bentrok di K baris).
    for (int x = 0; x < K; ++x)
      for (int y = x + 1; y < K; ++y)
        for (int d = 0; d <= K; ++d) {
          Mask<K> t;
          t.kosongkan();
          for (int j = 0; j + d < K; ++j) {
            Mask<K> u = P[x][j];
            u.dan(P[y][j + d]);
            t.atau(u);
            u = P[y][j];
            u.dan(P[x][j + d]);
            t.atau(u);
          }
          D[x][y][d] = t;
        }
    // 5. self[] untuk setiap himpunan C berisi tepat K kolom dengan kolom terkecil 0: semua permutasi, dikurangi yang
    //    membuat pasangan kolom berselisih d < K berada di baris berjarak d. Bentrok hanya bergantung pada selisih kolom,
    //    jadi himpunan lain (kolom terkecil c0 > 0) memakai entri himpunan yang sama setelah digeser c0 ke kiri. Entri
    //    disimpan di indeks C >> 1 (bit 0 selalu 1). Himpunan dijalani seperti pohon (isiSelf).
    Mask<K> semua;
    for (int i = 0; i < Mask<K>::W; ++i) semua.w[i] = ~0ull;
    if (F % 64 != 0) semua.w[Mask<K>::W - 1] = (1ull << (F % 64)) - 1;   // buang bit di luar F permutasi
    int c[K];
    isiSelf<0>(0u, c, semua);
  }

  // Mengisi self[] untuk semua himpunan yang kolom terbesarnya c[K-L] < ... < c[K-1] sudah dipilih. m = permutasi tanpa
  // bentrok di antara indeks K-L..K-1. Setiap tingkat memilih kolom indeks x = K-1-L (lebih kecil dari c[x+1]) dan hanya
  // memeriksa pasangan barunya (x, y), jadi akhiran yang sama tidak dihitung ulang. Urutan ini menghasilkan C yang naik,
  // sehingga self[] ditulis berurutan dari alamat kecil ke besar. Kolom indeks 0 selalu 0 (lihat langkah 5).
  template <int L>
  void isiSelf(unsigned C, int* c, const Mask<K>& m) {
    if constexpr (L == K) {
      self[C >> 1] = m;                            // c[0] = 0, jadi bit 0 dari C selalu 1
    } else {
      constexpr int x = K - 1 - L;                  // indeks kolom yang dipilih di tingkat ini
      const int batas = L == 0 ? N : c[x + 1];      // c[x] < c[x+1]; mulai dari x supaya indeks 0..x-1 masih muat
      const int akhir = x == 0 ? 1 : batas;        // kolom terkecil selalu 0 (lihat bangun, langkah 5)
      for (int cx = x; cx < akhir; ++cx) {
        Mask<K> m2 = m;
        for (int y = x + 1; y < K; ++y) {
          int d = c[y] - cx;
          m2.danBukan(D[x][y][d < K ? d : K]);
        }
        c[x] = cx;
        isiSelf<L + 1>(C | (1u << cx), c, m2);
      }
    }
  }
};
template <int N>
struct Tabel<N, 2> {                              // K = 2: ujung dua baris v4, tanpa tabel
  void bangun() {}
};

// Semua yang dibawa pencarian, sebagai satu pointer: data saring dan tabel blok.
template <int N, int K, class S>
struct Konteks {
  typename S::Data* data;
  Tabel<N, K> tabel;
};

// Pencarian untuk papan N x N dengan ratu baris 0 di kolom A (1 <= A <= (N-1)/2) dan blok K baris terakhir.
template <int N, int A, int K, class S>
struct Wakil {
  static constexpr unsigned penuh = (1u << N) - 1;
  static constexpr unsigned sisi = 1u | (1u << (N - 1));                                   // kolom 0 dan N-1
  static constexpr unsigned barisTengah = ((1u << (N - 1 - A)) - 1) & ~((2u << A) - 1);    // bit r: baris A+1..N-2-A
  static constexpr unsigned zona = ((2u << A) - 1) | (penuh & ~((1u << (N - 1 - A)) - 1)); // kolom 0..A, N-1-A..N-1
  typedef Konteks<N, K, S> Ktx;

  // Syarat wakil di dalam blok: larangKolom(c) = K bit, bit j = 1 kalau kolom c tidak boleh di baris N-K+j
  // (kolom sisi di baris tengah, atau kolom di luar zona di baris terakhir). larang = larangKolom(c) untuk semua c,
  // K bit per kolom (K*N <= 64). Ini mask syarat, bukan penempatan ratu.
  static constexpr unsigned larangKolom(int c) {
    unsigned m = 0;
    for (int j = 0; j < K; ++j) {
      int r = N - K + j;
      if ((c == 0 || c == N - 1) && ((barisTengah >> r) & 1u)) m |= 1u << j;
      if (j == K - 1 && !((zona >> c) & 1u)) m |= 1u << j;
    }
    return m;
  }
  static constexpr u64 larangSemua() {
    u64 p = 0;
    for (int c = 0; c < N; ++c) p |= (u64)larangKolom(c) << (K * c);
    return p;
  }
  static constexpr u64 larang = K > 2 ? larangSemua() : 0;

  // Blok: baris N-K..N-1 diisi sekaligus. kol = kolom terpakai, Z = sel blok yang diserang diagonal (K bit per kolom).
  static inline void blok(Ktx* k, unsigned kol, u64 Z, u64 jalur) {
    constexpr unsigned VM = (1u << K) - 1;
    const Tabel<N, K>& tb = k->tabel;
    unsigned C = penuh & ~kol;                    // tepat K kolom kosong
    Mask<K> m = tb.self[C >> (__builtin_ctz(C) + 1)];   // syarat (a): hanya bergantung pada jarak antarkolom
    const u64 ZL = Z | larang;                    // sel blok terlarang: diserang dari atas, atau melanggar syarat wakil
    unsigned sisa = C;
    // Kolom kosong ke-x diambil dengan ctz (urut naik) dan tidak disimpan di array, supaya tetap di register.
    for (int x = 0; x < K; ++x) {
      unsigned cx = __builtin_ctz(sisa);         // kolom kosong ke-x (urut naik)
      sisa &= sisa - 1;
      unsigned aman = ~(unsigned)(ZL >> (K * cx)) & VM;   // baris blok tempat kolom cx boleh diletakkan
      m.dan(tb.U[x][aman]);                               // syarat (b) untuk kolom cx
    }
    if (!m.ada()) return;                         // hampir selalu: tidak ada papan penuh di cabang ini
    // K kolom kosong, 4 bit per kolom (indeks x di bit 4x..4x+3): hanya dihitung kalau ada papan penuh.
    unsigned kolom = 0;
    for (unsigned r = C, x = 0; x < (unsigned)K; ++x) { kolom |= (unsigned)__builtin_ctz(r) << (4 * x); r &= r - 1; }
    // Satu loop untuk semua bit 1 (biasanya hanya satu): ambil dari kata 0 selama masih ada, lalu dari kata 1.
    u64 lo = m.w[0], hi = m.w[Mask<K>::W - 1];
    if constexpr (Mask<K>::W == 1) hi = 0;
    do {
      bool dariLo = lo != 0;
      u64 t = dariLo ? lo : hi;
      int s = __builtin_ctzll(t) + (dariLo ? 0 : 64);   // nomor permutasi yang lolos
      t &= t - 1;
      lo = dariLo ? t : lo;
      hi = dariLo ? hi : t;
      u64 P = jalur;
      for (int j = 0; j < K; ++j) P = (P << 4) | (u64)((kolom >> (4 * tb.perm[s][j])) & 15u);
      daun<N, S>(k->data, P);
    } while ((lo | hi) != 0);
  }

  // Backtracking baris demi baris dengan bitmask (sama dengan v4). Baris R punya kolom kandidat `bebas` (tidak kosong).
  //   kol / ka / ki : bit c = 1 jika (R, c) diserang lewat kolom / diagonal turun ke kanan / diagonal turun ke kiri
  //   Z             : sel blok yang diserang diagonal oleh ratu baris 0..R-1 (lihat PERUBAHAN v6; selalu 0 kalau K = 2)
  //   jalur         : kolom ratu baris 0..R-1
  template <int R>
  static void cari(Ktx* k, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 Z, u64 jalur) {
    constexpr int r1 = R + 1;                                           // baris anak
    constexpr unsigned izinSisi = ((barisTengah >> r1) & 1u) ? (penuh & ~sisi) : penuh;   // kolom sisi dilarang?
    // N ganjil dan A kolom tengah: ratu baris 1 hanya di kolom 0..A-1. R = 0 berarti anak = baris 1.
    constexpr unsigned izin = (R == 0 && 2 * A == N - 1) ? (izinSisi & ((1u << A) - 1)) : izinSisi;   // boleh di baris r1
    if constexpr (r1 == N - K && K > 2) {
      // Anak = baris pertama blok: setiap anak langsung diserahkan ke blok (tanpa cek buntu; blok sendiri tanpa cabang).
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned c = __builtin_ctz(bit);
        blok(k, kol | bit, Z | k->tabel.T[R][c], (jalur << 4) | (u64)c);
      } while (bebas != 0);
    } else if constexpr (r1 == N - 2) {
      // K = 2 (sama dengan v4): anak = baris N-2, tinggal dua kolom kosong x < y; (x lalu y) dan (y lalu x) dicek dengan
      // operasi bit tanpa percabangan.
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;   // serangan di baris N-2
        unsigned calon = izin & ~(kol2 | ka2 | ki2);  // kolom aman di baris N-2
        unsigned kosong = penuh & ~kol2;              // dua kolom yang belum terpakai
        unsigned x = kosong & (0u - kosong), y = kosong ^ x;
        unsigned ok1 = ((calon & x) != 0) & ((zona & y & ~(((ka2 | x) << 1) | ((ki2 | x) >> 1))) != 0);
        unsigned ok2 = ((calon & y) != 0) & ((zona & x & ~(((ka2 | y) << 1) | ((ki2 | y) >> 1))) != 0);
        if ((ok1 | ok2) != 0) {
          u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);
          u64 cx = (u64)__builtin_ctz(x), cy = (u64)__builtin_ctz(y);
          if (ok1) daun<N, S>(k->data, (((j2 << 4) | cx) << 4) | cy);
          if (ok2) daun<N, S>(k->data, (((j2 << 4) | cy) << 4) | cx);
        }
      } while (bebas != 0);
    } else {
      constexpr int d = N - 1 - r1;                   // jarak baris r1 ke baris terakhir (>= 2)
      do {
        unsigned bit = bebas & (0u - bebas);          // kandidat terkecil (bit 1 paling kanan)
        bebas ^= bit;                                 // coret dari daftar
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;   // serangan di baris r1
        unsigned calon = izin & ~(kol2 | ka2 | ki2);  // kandidat baris r1
        if (calon == 0) continue;                     // jalan buntu, tidak perlu turun
        if ((zona & ~(kol2 | (ka2 << d) | (ki2 >> d))) == 0) continue;   // zona baris terakhir sudah habis diserang
        unsigned c = __builtin_ctz(bit);
        u64 Z2 = Z;
        if constexpr (K > 2) Z2 |= k->tabel.T[R][c];  // serangan ratu baru ke baris blok
        cari<r1>(k, calon, kol2, ka2, ki2, Z2, (jalur << 4) | (u64)c);
      } while (bebas != 0);
    }
  }
};

// Menjalankan pencarian untuk A, A+1, ..., (N-1)/2 berturut-turut (if constexpr berhenti setelah A terakhir).
template <int N, int A, int K, class S>
void jalankanDari(Konteks<N, K, S>* k) {
  if constexpr (A <= (N - 1) / 2) {
    Wakil<N, A, K, S>::template cari<0>(k, 1u << A, 0u, 0u, 0u, 0, 0);
    jalankanDari<N, A + 1, K, S>(k);
  }
}

// Membuat konteks (tabel blok di stack), lalu menjalankan semua kelas A.
template <int N, int K, class S>
void mulai(typename S::Data* data) {
  Konteks<N, K, S> k;
  k.data = data;
  k.tabel.bangun();
  jalankanDari<N, 1, K, S>(&k);
}

// Pintu masuk mesin: semua solusi papan kosong n x n (1 <= n <= 16) yang lolos S::boleh, ditulis ke S::tujuan(data).
// K dipilih dari pengukuran: blok membayar pembuatan tabelnya hanya kalau pohonnya cukup besar (N >= 9; di N = 8 K = 4
// lebih lambat). Untuk N > 12 dipakai K = 2: tabel self[] tumbuh 2^(N-1) entri dan Z (K*N bit) bisa tidak muat di 64 bit.
template <class S>
void enumerasi(typename S::Data* data, int n) {
  switch (n) {
    case 1: if (S::boleh(data, 0)) keluarkan<1>(S::tujuan(data), 0); break;   // satu ratu di (0,0)
    case 4: mulai<4, 2, S>(data); break;
    case 5: mulai<5, 2, S>(data); break;
    case 6: mulai<6, 2, S>(data); break;
    case 7: mulai<7, 2, S>(data); break;
    case 8: mulai<8, 2, S>(data); break;
    case 9: mulai<9, 4, S>(data); break;
    case 10: mulai<10, 5, S>(data); break;
    case 11: mulai<11, 5, S>(data); break;
    case 12: mulai<12, 5, S>(data); break;
    case 13: mulai<13, 2, S>(data); break;
    case 14: mulai<14, 2, S>(data); break;
    case 15: mulai<15, 2, S>(data); break;
    case 16: mulai<16, 2, S>(data); break;
    default: break;                                 // n = 2 dan 3: tidak ada solusi
  }
}

std::vector<std::vector<int>> solveNQueens(int n) {
  Hasil hasil;
  if (n < 1 || n > 16) return hasil;              // di luar ukuran yang didukung (4 bit per kolom)
  // Batas atas banyak solusi: setiap solusi adalah permutasi kolom, jadi paling banyak n!. Dibatasi 2^16 supaya
  // pesanan tidak raksasa. Memori yang dipesan tetapi tidak ditulis tidak dihitung; kalau solusinya lebih banyak
  // dari pesanan, vector tumbuh sendiri (hasil tetap benar).
  unsigned batas = 1;
  for (int k = 2; k <= n && batas < 65536u; ++k) batas *= (unsigned)k;
  hasil.reserve(batas < 65536u ? batas : 65536u);
  enumerasi<SaringNormal>(&hasil, n);
  return hasil;                                   // dikembalikan tanpa disalin
}
