// Solver N-Queens kasus Holes v4, varian CEPAT (untuk papan Fastest): hibrida tiga mesin pencarian.
// Beda dengan v3: mesin 1 memakai mesin Normal v5 (blok K baris terakhir dengan mask permutasi) dan vector solusi dibuat
// dari array lokal (sekali salin, seperti Normal v4/v5). Mesin 2 dan 3 sama persis dengan v3; aturan pilih diukur ulang
// (n = 11 dan 12 kini memakai mesin 1 sampai lebih banyak lubang, lalu MRV).
#include "nqueens.h"

// IDE. Lubang hanya melarang ratu berdiri di sel itu; serangan menembusnya. Tiga cara mencari semua solusi:
//   1) MESIN SIMETRI (lubang sedikit): bangkitkan semua solusi papan kosong dengan simetri 8 arah (mesin Normal v5), lalu
//      tulis hanya bayangan yang tidak menaruh ratu di lubang. Satu tabel `hidup` (dibuat sekali per panggilan) memberi
//      mask 8 bit bayangan yang sah untuk setiap sel, jadi kedelapan bayangan dicek sekaligus dalam satu lintasan.
//   2) PENCARIAN LANGSUNG (lubang banyak, n <= 10; juga semua papan n = 13..16): backtracking baris demi baris; lubang
//      dicoret dari kandidat setiap baris.
//      Template pada N dan baris (seperti mesin v3) sehingga seluruh pencarian menjadi loop bersarang.
//   3) PENCARIAN MRV (lubang banyak, n = 11..12): baris berikutnya dipilih yang kandidatnya paling sedikit (most-constrained
//      first), kolom yang tidak punya calon memangkas, kolom dengan tepat satu calon langsung dipasang.
// Ketiganya menghasilkan himpunan solusi yang sama; aturan pilih di solveHoles() hanya soal waktu (diukur, lihat rencana).

typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// ======================================= Mesin 1: simetri 8 arah + mask bayangan =======================================
// Struktur pencarian sama dengan normal-v5-cepat.cpp (penjelasan lengkap ada di sana dan di rencana-normal-v5.md): wakil
// "jarak sudut terbesar", zona baris terakhir, baris 1 setengah kiri untuk N ganjil di kelas kolom tengah, dan blok K baris
// terakhir. Bedanya: daun() menghitung mask bayangan sah dari tabel hidup, dan nilai A yang ratu baris 0-nya sudah
// mematikan semua bayangan dilewati.
struct DataLubang {
  Hasil* hasil;                 // vector tujuan
  unsigned char hidup[16][16];  // hidup[r][c] bit k = 1: ratu wakil di (r, c) tidak membuat bayangan k berdiri di lubang
};
// Nomor bayangan k (sel wakil (r, c) dipetakan ke sel papan bayangan):
//   0 P (r, c)   1 H (r, n-1-c)   2 V (n-1-r, c)   3 R180 (n-1-r, n-1-c)
//   4 T (c, r)   5 R90 (c, n-1-r) 6 R270 (n-1-c, r) 7 AT (n-1-c, n-1-r)

// Menambahkan satu solusi (dalam bentuk jalur 4 bit per baris, baris 0 paling kiri) ke hasil sebagai vector<int>.
// Kolom dibongkar dulu ke array lokal b, lalu vector dibuat langsung dari b..b+N (satu alokasi, sekali salin).
// noinline: dipanggil dari 8 tempat di daun(); kode pembuatan vector cukup ada sekali.
template <int N>
__attribute__((noinline)) void keluarkan(Hasil* hasil, u64 t) {
  int b[N];
  for (int r = N - 1; r >= 0; --r) {              // 4 bit paling kanan = baris terakhir
    b[r] = (int)(t & 15u);
    t >>= 4;
  }
  hasil->emplace_back(b, b + N);
}

// Membalik urutan baris jalur: baris r menjadi baris N-1-r (cermin atas-bawah).
template <int N>
u64 balikBaris(u64 P) {
  u64 t = 0;
  for (int r = 0; r < N; ++r) {
    t = (t << 4) | (P & 15u);
    P >>= 4;
  }
  return t;
}

// Dipanggil untuk setiap papan penuh P yang lolos syarat wakil di pencarian (sama dengan v3).
// 1) m = AND hidup[r][kolom ratu baris r] untuk semua baris: bit k = 1 jika bayangan k tidak kena lubang. m = 0 -> selesai.
// 2) Seri: kalau ada bayangan lain yang ratu baris 0-nya juga di kolom A dan lebih kecil, P bukan wakil (bayangan itu
//    sendiri ditemukan pencarian) dan dilewati.
// 3) Tulis bayangan berbeda yang bit-nya 1 di m.
// noinline: kalau disalin ke pencarian, setiap simpul lebih lambat.
template <int N>
__attribute__((noinline)) void daun(DataLubang* d, u64 P) {
  unsigned m = 0xFFu;
  {
    u64 t = P;
    for (int r = N - 1; r >= 0; --r, t >>= 4) m &= d->hidup[r][t & 15u];
  }
  if (m == 0) return;
  const int atas = 4 * (N - 1);                   // posisi 4 bit milik baris 0
  u64 a = P >> atas;                              // kolom ratu baris 0
  u64 K = 0;                                      // angka N-1 di setiap baris: N-1-x untuk semua baris = K - P
  for (int r = 0; r < N; ++r) K = (K << 4) | (u64)(N - 1);
  u64 Q = 0;                                      // Q = "baris ratu di kolom c" untuk c = 0..N-1 (P dibaca per kolom)
  for (int r = 0; r < N; ++r) {
    int c = (int)((P >> (4 * (N - 1 - r))) & 15u);
    Q |= (u64)r << (4 * (N - 1 - c));
  }
  u64 V = balikBaris<N>(P), W = balikBaris<N>(Q);
  u64 H = K - P;        // cermin kiri-kanan (tidak ada pinjaman karena tiap 4 bit <= N-1)
  u64 R180 = K - V;     // putar 180 derajat
  u64 T = Q;            // cermin diagonal utama
  u64 R90 = K - Q;      // putar 90 derajat searah jarum jam
  u64 R270 = W;         // putar 270 derajat
  u64 AT = K - W;       // cermin diagonal kedua
  if ((H >> atas) == a && H < P) return;
  if ((V >> atas) == a && V < P) return;
  if ((R180 >> atas) == a && R180 < P) return;
  if ((T >> atas) == a && T < P) return;
  if ((R90 >> atas) == a && R90 < P) return;
  if ((R270 >> atas) == a && R270 < P) return;
  if ((AT >> atas) == a && AT < P) return;
  // Banyak bayangan berbeda: 2 kalau P tetap sama setelah diputar 90 derajat, 4 kalau sama setelah diputar 180, selain
  // itu 8. Bayangan yang papannya sama punya bit m yang sama, jadi cukup cek bit wakilnya.
  Hasil* hasil = d->hasil;
  if (m & 1u) keluarkan<N>(hasil, P);
  if (m & 2u) keluarkan<N>(hasil, H);
  if (R90 == P) return;
  if (m & 16u) keluarkan<N>(hasil, T);
  if (m & 32u) keluarkan<N>(hasil, R90);
  if (R180 == P) return;
  if (m & 8u) keluarkan<N>(hasil, R180);
  if (m & 4u) keluarkan<N>(hasil, V);
  if (m & 64u) keluarkan<N>(hasil, R270);
  if (m & 128u) keluarkan<N>(hasil, AT);
}

// ---- Mask permutasi dan tabel blok (sama persis dengan normal-v5-cepat.cpp) ----
constexpr int faktorial(int k) { return k <= 1 ? 1 : k * faktorial(k - 1); }

// Himpunan permutasi K indeks, 1 bit per permutasi, dalam W kata 64-bit (K = 4: 24 bit, 1 kata; K = 5: 120 bit, 2 kata).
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

// Tabel blok untuk papan N x N dan K baris terakhir. Dibuat sekali per panggilan (di stack), sekitar 70 KB untuk N = 12.
template <int N, int K>
struct Tabel {
  static constexpr int F = faktorial(K);          // banyak permutasi
  static constexpr int V = 1 << K;                // banyak himpunan baris
  unsigned char perm[F][K];      // perm[s][j] = indeks kolom (0..K-1) untuk baris blok j pada permutasi s
  Mask<K> U[K][V];               // U[x][v] = permutasi yang menaruh indeks x di salah satu baris yang bit-nya 1 di v
  unsigned char rev[V];          // rev[a] = a dengan urutan K bit dibalik
  Mask<K> self[1 << N];          // self[C] = permutasi yang K ratunya tidak saling serang; C = K kolom kosong (bit)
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
    // 3. rev[a]: bit i dari a menjadi bit K-1-i.
    for (int a = 0; a < V; ++a) {
      int r = 0;
      for (int i = 0; i < K; ++i)
        if ((a >> i) & 1) r |= 1 << (K - 1 - i);
      rev[a] = (unsigned char)r;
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
    // 5. self[C] untuk setiap himpunan C berisi tepat K kolom: semua permutasi, dikurangi yang membuat pasangan kolom
    //    berselisih d < K berada di baris berjarak d. Himpunan dijalani seperti pohon (isiSelf). Entri C lain tidak
    //    pernah dibaca, jadi tidak diisi.
    Mask<K> semua;
    for (int i = 0; i < Mask<K>::W; ++i) semua.w[i] = ~0ull;
    if (F % 64 != 0) semua.w[Mask<K>::W - 1] = (1ull << (F % 64)) - 1;   // buang bit di luar F permutasi
    int c[K];
    isiSelf<0>(0u, c, semua);
  }

  // Mengisi self[] untuk semua himpunan yang kolom terbesarnya c[K-L] < ... < c[K-1] sudah dipilih. m = permutasi tanpa
  // bentrok di antara indeks K-L..K-1. Setiap tingkat memilih kolom indeks x = K-1-L (lebih kecil dari c[x+1]) dan hanya
  // memeriksa pasangan barunya (x, y), jadi akhiran yang sama tidak dihitung ulang. Urutan ini menghasilkan C yang naik,
  // sehingga self[] ditulis berurutan dari alamat kecil ke besar.
  template <int L>
  void isiSelf(unsigned C, int* c, const Mask<K>& m) {
    if constexpr (L == K) {
      self[C] = m;
    } else {
      constexpr int x = K - 1 - L;                  // indeks kolom yang dipilih di tingkat ini
      const int batas = L == 0 ? N : c[x + 1];      // c[x] < c[x+1]; mulai dari x supaya indeks 0..x-1 masih muat
      for (int cx = x; cx < batas; ++cx) {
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
struct Tabel<N, 2> {                              // K = 2: ujung dua baris v3/v4, tanpa tabel
  void bangun() {}
};

// Semua yang dibawa pencarian mesin 1, sebagai satu pointer: data lubang dan tabel blok.
template <int N, int K>
struct Konteks {
  DataLubang* data;
  Tabel<N, K> tabel;
};

// Pencarian untuk papan N x N dengan ratu baris 0 di kolom A (1 <= A <= (N-1)/2) dan blok K baris terakhir.
template <int N, int A, int K>
struct Wakil {
  static constexpr unsigned penuh = (1u << N) - 1;
  static constexpr unsigned sisi = 1u | (1u << (N - 1));                                   // kolom 0 dan N-1
  static constexpr unsigned barisTengah = ((1u << (N - 1 - A)) - 1) & ~((2u << A) - 1);    // bit r: baris A+1..N-2-A
  static constexpr unsigned zona = ((2u << A) - 1) | (penuh & ~((1u << (N - 1 - A)) - 1)); // kolom 0..A, N-1-A..N-1
  typedef Konteks<N, K> Ktx;

  // larangKolom(c): K bit, bit j = 1 kalau kolom c tidak boleh di baris N-K+j (syarat wakil). Mask syarat, bukan ratu.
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

  // Blok: baris N-K..N-1 diisi sekaligus (lihat normal-v5-cepat.cpp).
  static inline void blok(Ktx* k, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
    constexpr unsigned VM = (1u << K) - 1;
    const Tabel<N, K>& tb = k->tabel;
    unsigned C = penuh & ~kol;                    // tepat K kolom kosong
    Mask<K> m = tb.self[C];                       // ratu blok tidak saling serang
    unsigned kaG = ka << (K - 1);
    unsigned sisa = C;
    for (int x = 0; x < K; ++x) {
      int cx = __builtin_ctz(sisa);               // kolom kosong ke-x (urut naik)
      sisa &= sisa - 1;
      unsigned dariKa = tb.rev[(kaG >> cx) & VM];
      unsigned dariKi = (ki >> cx) & VM;
      unsigned dilarang = (unsigned)(larang >> (K * cx)) & VM;
      unsigned aman = ~(dariKa | dariKi | dilarang) & VM;   // baris blok tempat kolom cx boleh diletakkan
      m.dan(tb.U[x][aman]);
    }
    if (!m.ada()) return;
    unsigned kolom = 0;                           // K kolom kosong, 4 bit per kolom
    for (unsigned r = C, x = 0; x < (unsigned)K; ++x) { kolom |= (unsigned)__builtin_ctz(r) << (4 * x); r &= r - 1; }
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
      daun<N>(k->data, P);
    } while ((lo | hi) != 0);
  }

  // Baris R punya kolom kandidat `bebas` (tidak kosong). kol/ka/ki: kolom dan dua diagonal yang diserang; jalur: kolom
  // ratu baris 0..R-1. cari<R> memanggil cari<R+1> (fungsi lain, bukan rekursi).
  template <int R>
  static void cari(Ktx* k, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
    constexpr int r1 = R + 1;
    constexpr unsigned izinSisi = ((barisTengah >> r1) & 1u) ? (penuh & ~sisi) : penuh;   // kolom sisi dilarang?
    // N ganjil dan A kolom tengah: ratu baris 1 hanya di kolom 0..A-1 (cermin kiri-kanan diputuskan di baris 1).
    constexpr unsigned izin = (R == 0 && 2 * A == N - 1) ? (izinSisi & ((1u << A) - 1)) : izinSisi;
    if constexpr (r1 == N - K && K > 2) {
      do {                                            // anak = baris pertama blok
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        blok(k, kol | bit, (ka | bit) << 1, (ki | bit) >> 1, (jalur << 4) | (u64)__builtin_ctz(bit));
      } while (bebas != 0);
    } else if constexpr (r1 == N - 2) {
      // Anak = baris N-2: tinggal dua kolom kosong x < y, dua kemungkinan dicek dengan operasi bit.
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = izin & ~(kol2 | ka2 | ki2);
        unsigned kosong = penuh & ~kol2;
        unsigned x = kosong & (0u - kosong), y = kosong ^ x;
        unsigned ok1 = ((calon & x) != 0) & ((zona & y & ~(((ka2 | x) << 1) | ((ki2 | x) >> 1))) != 0);
        unsigned ok2 = ((calon & y) != 0) & ((zona & x & ~(((ka2 | y) << 1) | ((ki2 | y) >> 1))) != 0);
        if ((ok1 | ok2) != 0) {
          u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);
          u64 cx = (u64)__builtin_ctz(x), cy = (u64)__builtin_ctz(y);
          if (ok1) daun<N>(k->data, (((j2 << 4) | cx) << 4) | cy);
          if (ok2) daun<N>(k->data, (((j2 << 4) | cy) << 4) | cx);
        }
      } while (bebas != 0);
    } else {
      constexpr int jarak = N - 1 - r1;               // jarak baris r1 ke baris terakhir (>= 2)
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = izin & ~(kol2 | ka2 | ki2);
        if (calon == 0) continue;                     // jalan buntu
        if ((zona & ~(kol2 | (ka2 << jarak) | (ki2 >> jarak))) == 0) continue;   // zona baris terakhir habis
        cari<r1>(k, calon, kol2, ka2, ki2, (jalur << 4) | (u64)__builtin_ctz(bit));
      } while (bebas != 0);
    }
  }
};

// Menjalankan pencarian untuk A, A+1, ..., (N-1)/2. A dilewati kalau ratu (0, A) sudah membuat semua bayangan kena lubang.
template <int N, int A, int K>
void jalankanDari(Konteks<N, K>* k) {
  if constexpr (A <= (N - 1) / 2) {
    if (k->data->hidup[0][A] != 0) Wakil<N, A, K>::template cari<0>(k, 1u << A, 0u, 0u, 0u, 0);
    jalankanDari<N, A + 1, K>(k);
  }
}

// Membuat konteks (tabel blok di stack), lalu menjalankan semua kelas A.
template <int N, int K>
void mulai(DataLubang* d) {
  Konteks<N, K> k;
  k.data = d;
  k.tabel.bangun();
  jalankanDari<N, 1, K>(&k);
}

void enumerasi(DataLubang* d, int n) {            // n = 4..12 (n >= 13 memakai mesin 2); K sama dengan Normal v5
  switch (n) {
    case 4: mulai<4, 2>(d); break;
    case 5: mulai<5, 2>(d); break;
    case 6: mulai<6, 2>(d); break;
    case 7: mulai<7, 2>(d); break;
    case 8: mulai<8, 2>(d); break;
    case 9: mulai<9, 2>(d); break;
    case 10: mulai<10, 4>(d); break;
    case 11: mulai<11, 5>(d); break;
    case 12: mulai<12, 5>(d); break;
    default: break;
  }
}

// =============================== Mesin 2: pencarian langsung baris demi baris (template) ===============================
// Papan boleh dicari dalam salah satu dari 4 ARAH (lihat solveHoles); solusinya diubah balik ke papan asli di simpanL().
struct DataL {
  Hasil* hasil;
  int arah;                  // 0 asli, 1 dibalik atas-bawah, 2 ditranspos, 3 ditranspos lalu dibalik atas-bawah
  unsigned boleh[16];        // boleh[i]: bit c = 1 jika sel (i, c) papan yang DICARI bukan lubang
};

// Menulis jalur (kolom ratu baris i papan yang dicari, 4 bit per baris, baris 0 paling kiri) sebagai solusi papan asli.
template <int N>
__attribute__((noinline)) void simpanL(DataL* d, u64 t) {
  d->hasil->emplace_back(N);
  int* v = d->hasil->back().data();
  const int arah = d->arah;
  for (int i = N - 1; i >= 0; --i, t >>= 4) {
    int k = (int)(t & 15u);                        // ratu di sel (i, k) papan yang dicari
    if (arah == 0) v[i] = k;                       // = sel asli (i, k)
    else if (arah == 1) v[N - 1 - i] = k;          // = sel asli (N-1-i, k)
    else if (arah == 2) v[k] = i;                  // = sel asli (k, i)
    else v[k] = N - 1 - i;                         // = sel asli (k, N-1-i)
  }
}

template <int N>
struct Langsung {
  static constexpr unsigned penuh = (1u << N) - 1;
  // Sama dengan Wakil::cari tanpa syarat wakil: kandidat baris r1 = boleh[r1] tanpa sel yang diserang. Cek dini: baris
  // terakhir harus masih punya sel bebas yang tidak diserang.
  template <int R>
  static void cari(DataL* d, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
    constexpr int r1 = R + 1;
    if constexpr (r1 == N - 2) {
      const unsigned b2 = d->boleh[N - 2], b1 = d->boleh[N - 1];
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = b2 & ~(kol2 | ka2 | ki2);    // kandidat baris N-2
        unsigned kosong = penuh & ~kol2;              // dua kolom yang belum terpakai
        unsigned x = kosong & (0u - kosong), y = kosong ^ x;
        unsigned ok1 = ((calon & x) != 0) & ((b1 & y & ~(((ka2 | x) << 1) | ((ki2 | x) >> 1))) != 0);
        unsigned ok2 = ((calon & y) != 0) & ((b1 & x & ~(((ka2 | y) << 1) | ((ki2 | y) >> 1))) != 0);
        if ((ok1 | ok2) != 0) {
          u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);
          u64 cx = (u64)__builtin_ctz(x), cy = (u64)__builtin_ctz(y);
          if (ok1) simpanL<N>(d, (((j2 << 4) | cx) << 4) | cy);
          if (ok2) simpanL<N>(d, (((j2 << 4) | cy) << 4) | cx);
        }
      } while (bebas != 0);
    } else {
      constexpr int jarak = N - 1 - r1;
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = d->boleh[r1] & ~(kol2 | ka2 | ki2);
        if (calon == 0) continue;
        if ((d->boleh[N - 1] & ~(kol2 | (ka2 << jarak) | (ki2 >> jarak))) == 0) continue;
        cari<r1>(d, calon, kol2, ka2, ki2, (jalur << 4) | (u64)__builtin_ctz(bit));
      } while (bebas != 0);
    }
  }
};

void langsung(DataL* d, int n) {                  // n = 4..16, boleh[0] tidak kosong
  switch (n) {
    case 4: Langsung<4>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 5: Langsung<5>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 6: Langsung<6>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 7: Langsung<7>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 8: Langsung<8>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 9: Langsung<9>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 10: Langsung<10>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 11: Langsung<11>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 12: Langsung<12>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 13: Langsung<13>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 14: Langsung<14>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 15: Langsung<15>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 16: Langsung<16>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    default: break;
  }
}

// ========================== Mesin 3: MRV (baris yang paling sedikit kandidatnya dicari dulu) ==========================
// Baris tidak lagi diisi berurutan, jadi diagonal disimpan ABSOLUT: d1 bit (r + c), d2 bit (c - r + N - 1). Kandidat baris
// j = boleh[j] tanpa kolom terpakai, tanpa d1 >> j, tanpa d2 >> (N-1-j). Jalur: kolom ratu baris r di bit 4r..4r+3.
struct DataM {
  Hasil* hasil;
  unsigned boleh[16];        // boleh[r]: bit c = 1 jika (r, c) bukan lubang
};

template <int N>
__attribute__((noinline)) void simpanM(DataM* d, u64 t) {
  d->hasil->emplace_back(N);
  int* v = d->hasil->back().data();
  for (int r = 0; r < N; ++r, t >>= 4) v[r] = (int)(t & 15u);
}

template <int N, int L>   // L = banyak baris yang belum terisi (>= 1); sisa = mask baris itu
struct Mrv {
  static constexpr unsigned penuh = (1u << N) - 1;
  static unsigned kand(const DataM* d, int j, unsigned kol, unsigned d1, unsigned d2) {
    return d->boleh[j] & ~(kol | (d1 >> j) | (d2 >> (N - 1 - j))) & penuh;
  }
  static void cari(DataM* d, unsigned sisa, unsigned kol, unsigned d1, unsigned d2, u64 jalur) {
    if constexpr (L == 1) {
      // Satu baris dan satu kolom tersisa: paling banyak satu kandidat.
      int j = __builtin_ctz(sisa);
      unsigned x = kand(d, j, kol, d1, d2);
      if (x) simpanM<N>(d, jalur | ((u64)__builtin_ctz(x) << (4 * j)));
    } else if constexpr (L == 2) {
      // Dua baris j1 < j2 dan dua kolom x < y: dua kemungkinan. Keduanya bentrok diagonal kalau j2 - j1 = y - x.
      int j1 = __builtin_ctz(sisa), j2 = 31 - __builtin_clz(sisa);
      unsigned bebasK = penuh & ~kol;
      unsigned x = bebasK & (0u - bebasK), y = bebasK ^ x;
      int cx = __builtin_ctz(x), cy = __builtin_ctz(y);
      if (j2 - j1 == cy - cx) return;
      unsigned a = kand(d, j1, kol, d1, d2), b = kand(d, j2, kol, d1, d2);
      if ((a & x) && (b & y)) simpanM<N>(d, jalur | ((u64)cx << (4 * j1)) | ((u64)cy << (4 * j2)));
      if ((a & y) && (b & x)) simpanM<N>(d, jalur | ((u64)cy << (4 * j1)) | ((u64)cx << (4 * j2)));
    } else {
      // Pindai L baris sisa (trip count konstanta, di-unroll compiler). Untuk setiap baris: kandidat x, lalu
      //   kunci = (banyak kandidat << 4) | j, minimum kunci = baris dengan kandidat paling sedikit (tanpa percabangan);
      //   satu/dua = kolom yang muncul di >= 1 / >= 2 baris (penghitung bit paralel).
      unsigned satu = 0, dua = 0, terbaik = ~0u, s = sisa;
      for (int i = 0; i < L; ++i) {
        int j = __builtin_ctz(s);
        s &= s - 1;
        unsigned x = kand(d, j, kol, d1, d2);
        unsigned kunci = ((unsigned)__builtin_popcount(x) << 4) | (unsigned)j;
        terbaik = kunci < terbaik ? kunci : terbaik;
        dua |= satu & x;
        satu |= x;
      }
      if ((terbaik >> 4) == 0) return;               // ada baris tanpa kandidat: buntu
      unsigned bebasK = penuh & ~kol;
      if (bebasK & ~satu) return;                    // ada kolom kosong yang tidak bisa diisi baris mana pun: buntu
      int bj = (int)(terbaik & 15u);
      unsigned bb;
      unsigned tunggal = bebasK & ~dua;              // kolom dengan tepat satu baris calon
      if ((terbaik >> 4) > 1 && tunggal != 0) {
        // Kolom itu harus diisi baris satu-satunya: satu cabang saja (lebih baik dari baris dengan >= 2 kandidat).
        bb = tunggal & (0u - tunggal);
        for (unsigned t = sisa;; t &= t - 1) {
          bj = __builtin_ctz(t);
          if (kand(d, bj, kol, d1, d2) & bb) break;
        }
      } else {
        bb = kand(d, bj, kol, d1, d2);
      }
      // Satu titik panggil untuk semua cabang: Binaryen menyatukan Mrv<N, L-1> ke sini (loop bersarang, tanpa panggilan).
      unsigned s2 = sisa & ~(1u << bj);
      do {
        unsigned bit = bb & (0u - bb);
        bb ^= bit;
        int c = __builtin_ctz(bit);
        Mrv<N, L - 1>::cari(d, s2, kol | bit, d1 | (1u << (bj + c)), d2 | (1u << (c - bj + N - 1)),
                            jalur | ((u64)c << (4 * bj)));
      } while (bb != 0);
    }
  }
};

void mrv(DataM* d, int n) {                       // n = 4..12 (n >= 13 memakai mesin 2)
  switch (n) {
    case 4: Mrv<4, 4>::cari(d, 0xFu, 0, 0, 0, 0); break;
    case 5: Mrv<5, 5>::cari(d, 0x1Fu, 0, 0, 0, 0); break;
    case 6: Mrv<6, 6>::cari(d, 0x3Fu, 0, 0, 0, 0); break;
    case 7: Mrv<7, 7>::cari(d, 0x7Fu, 0, 0, 0, 0); break;
    case 8: Mrv<8, 8>::cari(d, 0xFFu, 0, 0, 0, 0); break;
    case 9: Mrv<9, 9>::cari(d, 0x1FFu, 0, 0, 0, 0); break;
    case 10: Mrv<10, 10>::cari(d, 0x3FFu, 0, 0, 0, 0); break;
    case 11: Mrv<11, 11>::cari(d, 0x7FFu, 0, 0, 0, 0); break;
    case 12: Mrv<12, 12>::cari(d, 0xFFFu, 0, 0, 0, 0); break;
    default: break;
  }
}

// ============================================== Pintu masuk dan aturan pilih ==============================================
// Membalik urutan n bit terbawah: bit c menjadi bit n-1-c (cermin kiri-kanan satu baris).
unsigned balikBit(unsigned x, int n) {
  unsigned y = 0;
  for (int i = 0; i < n; ++i, x >>= 1) y = (y << 1) | (x & 1u);
  return y;
}

// Aturan pilih mesin. n <= 10: diukur di v3 (rencana-holes-v3.md bagian 3). n = 11, 12: diukur ulang dengan mesin 1 v4
// (mesin Normal v5) memakai kode pengukur tester (tbench, instance baru) di papan silang sekitar batas
// (rencana-normal-v5.md, bagian Holes):
//   n <= 10: lubang <= 2n - 3              -> mesin 1 (simetri), selain itu mesin 2 (langsung)
//   n = 11 : lubang <= 25                  -> mesin 1, selain itu mesin 3 (MRV)
//   n = 12 : lubang <= 29                  -> mesin 1, selain itu mesin 3 (MRV)
//   n = 13..16 (di luar N kompetisi 4..12) selalu mesin 2.
// PAKSA (untuk uji dan bench): 1/2/3 = selalu mesin itu; 0 = aturan di atas.
#ifndef PAKSA
#define PAKSA 0
#endif

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  Hasil hasil;
  if (n < 1 || n > 16 || (int)grid.size() != n) return hasil;   // di luar ukuran yang didukung
  const unsigned penuh = (1u << n) - 1;
  unsigned lb[16], lk[16];        // bit c dari lb[r] = bit r dari lk[c] = 1 jika (r, c) lubang
  for (int c = 0; c < n; ++c) lk[c] = 0;
  int lubang = 0;
  unsigned batas = 1;             // batas atas banyak solusi: hasil kali banyak sel bebas per baris (maks 2^16)
  for (int r = 0; r < n; ++r) {
    if ((int)grid[r].size() != n) return hasil;
    unsigned m = 0;
    for (int c = 0; c < n; ++c)
      if (grid[r][c] == 'H') {
        m |= 1u << c;
        lk[c] |= 1u << r;
      }
    lb[r] = m;
    lubang += __builtin_popcount(m);
    if (batas < 65536u) batas *= (unsigned)__builtin_popcount(penuh & ~m);
  }
  if (batas == 0) return hasil;                    // ada baris penuh lubang: tidak ada solusi
  for (int c = 0; c < n; ++c)
    if (lk[c] == penuh) return hasil;              // ada kolom penuh lubang: tidak ada solusi
  // Pesan tempat dengan batas atas: bagian yang tidak terpakai tidak pernah ditulis.
  hasil.reserve(batas < 65536u ? batas : 65536u);
  if (n == 1) {                                    // papan 1x1 tanpa lubang
    hasil.emplace_back(1);
    return hasil;
  }
  if (n < 4) return hasil;                         // n = 2, 3: tidak ada solusi

  int mesin = PAKSA;
  if (mesin == 0) {
    if (n <= 10) mesin = lubang <= 2 * n - 3 ? 1 : 2;
    else if (n == 11) mesin = lubang <= 25 ? 1 : 3;
    else mesin = lubang <= 29 ? 1 : 3;              // n = 12 (n > 12 diganti mesin 2 di bawah)
  }
  if (n > 12) mesin = 2;                           // n 13..16 (di luar kompetisi): hanya mesin 2, supaya kode tidak membengkak

  if (mesin == 1) {
    DataLubang d;
    d.hasil = &hasil;
    for (int r = 0; r < n; ++r) {
      unsigned s[8];   // s[k]: bit c = 1 jika ratu wakil di (r, c) tidak membuat bayangan k berdiri di lubang
      s[0] = ~lb[r];                         // P:    (r, c)
      s[1] = ~balikBit(lb[r], n);            // H:    (r, n-1-c)
      s[2] = ~lb[n - 1 - r];                 // V:    (n-1-r, c)
      s[3] = ~balikBit(lb[n - 1 - r], n);    // R180: (n-1-r, n-1-c)
      s[4] = ~lk[r];                         // T:    (c, r)       lubang jika bit r dari lb[c] = bit c dari lk[r]
      s[5] = ~lk[n - 1 - r];                 // R90:  (c, n-1-r)
      s[6] = ~balikBit(lk[r], n);            // R270: (n-1-c, r)
      s[7] = ~balikBit(lk[n - 1 - r], n);    // AT:   (n-1-c, n-1-r)
      for (int c = 0; c < n; ++c) {
        unsigned h = 0;
        for (int k = 0; k < 8; ++k) h |= ((s[k] >> c) & 1u) << k;
        d.hidup[r][c] = (unsigned char)h;
      }
    }
    enumerasi(&d, n);
  } else if (mesin == 3) {
    DataM d;
    d.hasil = &hasil;
    for (int r = 0; r < n; ++r) d.boleh[r] = penuh & ~lb[r];
    mrv(&d, n);
  } else {
    // Pilih arah: lubang di baris-baris awal memangkas paling banyak, jadi pilih arah dengan skor terbesar,
    // skor = jumlah (banyak lubang di baris i papan yang dicari) * (n - i).
    int skor[4] = {0, 0, 0, 0};
    for (int q = 0; q < n; ++q) {
      int hb = __builtin_popcount(lb[q]), hk = __builtin_popcount(lk[q]);
      skor[0] += hb * (n - q);                     // asli: baris q dicari di urutan ke-q
      skor[1] += hb * (q + 1);                     // dibalik: baris q dicari di urutan ke-(n-1-q)
      skor[2] += hk * (n - q);                     // ditranspos: kolom q menjadi baris q
      skor[3] += hk * (q + 1);                     // ditranspos lalu dibalik: kolom q menjadi baris n-1-q
    }
    DataL d;
    d.hasil = &hasil;
    d.arah = 0;
    for (int a = 1; a < 4; ++a)
      if (skor[a] > skor[d.arah]) d.arah = a;
    for (int i = 0; i < n; ++i) {
      unsigned m = d.arah == 0 ? lb[i] : d.arah == 1 ? lb[n - 1 - i] : d.arah == 2 ? lk[i] : lk[n - 1 - i];
      d.boleh[i] = penuh & ~m;
    }
    langsung(&d, n);
  }
  return hasil;
}
