// Solver N-Queens kasus Holes v2, varian CEPAT (untuk papan Fastest): hibrida dua mesin pencarian.
#include "nqueens.h"

// IDE. Lubang hanya melarang ratu berdiri di sel itu; serangan menembusnya. Ada dua cara mencari semua solusi:
//   1) MESIN SIMETRI: bangkitkan SEMUA solusi N-Queens tanpa lubang dengan simetri 8 arah (mesin Normal v3, disalin apa
//      adanya dari normal-v3-cepat.cpp), lalu tuliskan hanya bayangan yang tidak menaruh ratu di lubang (SaringLubang).
//      Biayanya hampir tetap, berapa pun lubangnya.
//   2) PENCARIAN LANGSUNG: backtracking baris demi baris; lubang dicoret dari kandidat setiap baris. Makin banyak lubang,
//      makin kecil pohonnya.
// Papan dengan lubang sedikit memakai mesin 1, papan dengan lubang banyak memakai mesin 2 (aturan di solveHoles()).

// ===================================== Mesin 1: Normal v3 + saring lubang =====================================
// Bagian dari typedef sampai enumerasi() sama persis dengan normal-v3-cepat.cpp (penjelasan lengkap ada di sana dan di
// rencana-normal-v3.md). Bedanya hanya saringan: SaringLubang menggantikan SaringNormal.
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// Menambahkan satu solusi (dalam bentuk jalur) ke hasil sebagai vector<int> berisi tepat N angka.
// noinline: dipanggil dari 8 tempat di daun(); kode pembuatan vector cukup ada sekali.
template <int N>
__attribute__((noinline)) void keluarkan(Hasil* hasil, u64 t) {
  hasil->emplace_back(N);                         // vector<int> berisi N angka 0
  int* v = hasil->back().data();
  for (int r = N - 1; r >= 0; --r) {              // 4 bit paling kanan = baris terakhir
    v[r] = (int)(t & 15u);
    t >>= 4;
  }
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

// ---- ANTARMUKA SARING --------------------------------------------------------------------------------------------
// Mesin ini membangkitkan semua solusi papan kosong. Setiap bayangan yang sudah jadi dilewatkan ke S::boleh() dulu dan
// hanya ditulis kalau hasilnya true. S adalah tipe (tanpa objek) dengan tiga anggota:
//   typedef ... Data;                         data yang dibawa pencarian sebagai satu pointer (tanpa salinan)
//   static Hasil* tujuan(Data* d);            vector tujuan solusi
//   static bool boleh(const Data* d, u64 t);  true = bayangan t (format jalur) boleh ditulis
// Holes: Data berisi papan lubang; boleh() menolak bayangan yang menaruh ratu di lubang.
struct DataLubang {
  Hasil* hasil;                 // vector tujuan
  int n;                        // ukuran papan
  unsigned short lubang[16];    // lubang[r]: bit c = 1 jika (r, c) lubang
};
struct SaringLubang {
  typedef DataLubang Data;
  static Hasil* tujuan(Data* d) { return d->hasil; }
  static bool boleh(const Data* d, u64 t) {        // t: 4 bit per baris, baris n-1 di 4 bit paling kanan
    for (int r = d->n - 1; r >= 0; --r, t >>= 4)
      if ((d->lubang[r] >> (t & 15u)) & 1u) return false;   // ratu baris r berdiri di lubang
    return true;
  }
};

// Dipanggil untuk setiap papan penuh P yang lolos syarat wakil di pencarian. Kalau ada bayangan lain yang ratu baris
// 0-nya juga di kolom A dan lebih kecil, P bukan wakil (bayangan itu sendiri ditemukan pencarian) dan dilewati. Selain
// itu semua bayangan yang berbeda dilewatkan ke saring dan ditulis.
// noinline: kalau disalin ke cari(), cari() membengkak dan setiap simpul lebih lambat. Optimizer WASM (Binaryen) tetap
// menyalin fungsi yang hanya punya satu pemanggil, tetapi daun<N> dipanggil dari dua tempat di setiap Wakil<N, A>.
template <int N, class S>
__attribute__((noinline)) void daun(typename S::Data* data, u64 P) {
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
  u64 H = K - P;        // cermin kiri-kanan: kolom c -> N-1-c (tidak ada pinjaman karena tiap 4 bit <= N-1)
  u64 R180 = K - V;     // putar 180 derajat = cermin atas-bawah lalu kiri-kanan
  u64 T = Q;            // cermin diagonal utama: (r, c) -> (c, r)
  u64 R90 = K - Q;      // putar 90 derajat searah jarum jam: (r, c) -> (c, N-1-r)
  u64 R270 = W;         // putar 270 derajat: (r, c) -> (N-1-c, r)
  u64 AT = K - W;       // cermin diagonal kedua: (r, c) -> (N-1-c, N-1-r)
  // Seri: bayangan yang ratu baris 0-nya juga di kolom A memenuhi syarat wakil yang sama. H hanya bisa seri kalau A
  // kolom tengah (N ganjil).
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

// Pencarian untuk papan N x N dengan ratu baris 0 di kolom A (1 <= A <= (N-1)/2). Semua mask di bawah konstanta.
template <int N, int A, class S>
struct Wakil {
  static constexpr unsigned penuh = (1u << N) - 1;
  static constexpr unsigned sisi = 1u | (1u << (N - 1));                                   // kolom 0 dan N-1
  static constexpr unsigned barisTengah = ((1u << (N - 1 - A)) - 1) & ~((2u << A) - 1);    // bit r: baris A+1..N-2-A
  static constexpr unsigned zona = ((2u << A) - 1) | (penuh & ~((1u << (N - 1 - A)) - 1)); // kolom 0..A, N-1-A..N-1

  // Backtracking baris demi baris dengan bitmask. Baris R punya kolom kandidat `bebas` (pemanggil menjamin tidak kosong).
  //   kol / ka / ki : bit c = 1 jika (R, c) diserang lewat kolom / diagonal turun ke kanan / diagonal turun ke kiri
  //   jalur         : kolom ratu baris 0..R-1
  // R adalah parameter template, jadi cari<R> memanggil cari<R+1> (fungsi lain, bukan rekursi) dan semua yang hanya
  // bergantung pada baris (kolom yang boleh, jarak ke baris terakhir, jenis baris) sudah dihitung compiler.
  template <int R>
  static void cari(typename S::Data* data, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
    constexpr int r1 = R + 1;                                           // baris anak
    constexpr unsigned izin = ((barisTengah >> r1) & 1u) ? (penuh & ~sisi) : penuh;   // kolom yang boleh di baris r1
    if constexpr (r1 == N - 2) {
      // Anak = baris N-2. Setelah ratu baris R dipasang, tinggal dua kolom kosong x < y untuk baris N-2 dan N-1, jadi
      // hanya ada dua kemungkinan: (x lalu y) atau (y lalu x). Keduanya dicek dengan operasi bit tanpa percabangan; yang
      // tersisa satu `if` yang hampir selalu salah (cabang buntu), sehingga mudah ditebak prosesor.
      do {
        unsigned bit = bebas & (0u - bebas);          // kandidat terkecil (bit 1 paling kanan)
        bebas ^= bit;                                 // coret dari daftar
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;   // serangan di baris N-2
        unsigned calon = izin & ~(kol2 | ka2 | ki2);  // kolom aman di baris N-2
        unsigned kosong = penuh & ~kol2;              // dua kolom yang belum terpakai
        unsigned x = kosong & (0u - kosong), y = kosong ^ x;
        // x di baris N-2 dan y di baris N-1 (y harus di zona dan tidak diserang, termasuk oleh ratu x); lalu sebaliknya
        unsigned ok1 = ((calon & x) != 0) & ((zona & y & ~(((ka2 | x) << 1) | ((ki2 | x) >> 1))) != 0);
        unsigned ok2 = ((calon & y) != 0) & ((zona & x & ~(((ka2 | y) << 1) | ((ki2 | y) >> 1))) != 0);
        if ((ok1 | ok2) != 0) {
          u64 j2 = (jalur << 4) | (u64)__builtin_ctz(bit);
          u64 cx = (u64)__builtin_ctz(x), cy = (u64)__builtin_ctz(y);
          if (ok1) daun<N, S>(data, (((j2 << 4) | cx) << 4) | cy);
          if (ok2) daun<N, S>(data, (((j2 << 4) | cy) << 4) | cx);
        }
      } while (bebas != 0);
    } else {
      constexpr int d = N - 1 - r1;                   // jarak baris r1 ke baris terakhir (>= 2)
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;   // serangan di baris r1
        unsigned calon = izin & ~(kol2 | ka2 | ki2);  // kandidat baris r1
        if (calon == 0) continue;                     // jalan buntu, tidak perlu turun
        if ((zona & ~(kol2 | (ka2 << d) | (ki2 >> d))) == 0) continue;   // zona baris terakhir sudah habis diserang
        cari<r1>(data, calon, kol2, ka2, ki2, (jalur << 4) | (u64)__builtin_ctz(bit));
      } while (bebas != 0);
    }
  }
};

// Menjalankan pencarian untuk A, A+1, ..., (N-1)/2 berturut-turut (if constexpr berhenti setelah A terakhir).
template <int N, int A, class S>
void jalankanDari(typename S::Data* data) {
  if constexpr (A <= (N - 1) / 2) {
    Wakil<N, A, S>::template cari<0>(data, 1u << A, 0u, 0u, 0u, 0);
    jalankanDari<N, A + 1, S>(data);
  }
}

// Pintu masuk mesin: semua solusi papan kosong n x n (1 <= n <= 16) yang lolos S::boleh, ditulis ke S::tujuan(data).
template <class S>
void enumerasi(typename S::Data* data, int n) {
  switch (n) {
    case 1: if (S::boleh(data, 0)) keluarkan<1>(S::tujuan(data), 0); break;   // satu ratu di (0,0)
    case 4: jalankanDari<4, 1, S>(data); break;
    case 5: jalankanDari<5, 1, S>(data); break;
    case 6: jalankanDari<6, 1, S>(data); break;
    case 7: jalankanDari<7, 1, S>(data); break;
    case 8: jalankanDari<8, 1, S>(data); break;
    case 9: jalankanDari<9, 1, S>(data); break;
    case 10: jalankanDari<10, 1, S>(data); break;
    case 11: jalankanDari<11, 1, S>(data); break;
    case 12: jalankanDari<12, 1, S>(data); break;
    case 13: jalankanDari<13, 1, S>(data); break;
    case 14: jalankanDari<14, 1, S>(data); break;
    case 15: jalankanDari<15, 1, S>(data); break;
    case 16: jalankanDari<16, 1, S>(data); break;
    default: break;                                 // n = 2 dan 3: tidak ada solusi
  }
}

// ====================================== Mesin 2: pencarian langsung (Holes v1) ======================================
// Struct menyimpan data yang sama untuk seluruh pencarian, supaya fungsi rekursif cukup 6 argumen (this + 5). Di WASM
// (V8, x64) argumen yang sedikit tetap di register; versi dengan 9-12 argumen terukur 25-60 % lebih lambat.
// Papan boleh dicari dalam salah satu dari 4 ARAH (lihat solveHoles); solusinya diubah balik ke papan asli di simpan().
struct Langsung {
  Hasil* hasil;                 // tempat menyimpan solusi
  int n;                        // ukuran papan
  int arah;                     // 0 asli, 1 dibalik atas-bawah, 2 ditranspos, 3 ditranspos lalu dibalik atas-bawah
  unsigned short boleh[16];     // boleh[i]: bit j = 1 jika sel (i, j) papan yang DICARI bukan lubang
  signed char kolom[16];        // kolom[i] = kolom ratu baris i (papan yang dicari) pada solusi yang sedang dibangun

  // Menuliskan solusi di kolom[] sebagai solusi papan asli. noinline + dua pemanggil (cari dan papan 1x1 di solveHoles):
  // isi emplace_back tidak disalin ke dalam cari().
  __attribute__((noinline)) void simpan() {
    hasil->emplace_back();
    std::vector<int>& v = hasil->back();
    v.resize(n);
    if (arah == 0) for (int i = 0; i < n; ++i) v[i] = kolom[i];               // sel (i, k) = sel asli (i, k)
    else if (arah == 1) for (int i = 0; i < n; ++i) v[n - 1 - i] = kolom[i];  // sel (i, k) = sel asli (n-1-i, k)
    else if (arah == 2) for (int i = 0; i < n; ++i) v[kolom[i]] = i;          // sel (i, k) = sel asli (k, i)
    else for (int i = 0; i < n; ++i) v[kolom[i]] = n - 1 - i;                 // sel (i, k) = sel asli (k, n-1-i)
  }

  // Baris i punya kandidat `bebas` (pemanggil menjamin tidak kosong). kol/ka/ki: kolom dan dua diagonal yang diserang.
  void cari(int i, unsigned bebas, unsigned kol, unsigned ka, unsigned ki) {
    do {
      unsigned bit = bebas & (0u - bebas);        // kandidat terkecil
      bebas ^= bit;
      kolom[i] = (signed char)__builtin_ctz(bit);
      if (i + 1 == n) {                           // baris terakhir terisi: satu solusi
        simpan();
        continue;
      }
      unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
      unsigned calon = boleh[i + 1] & ~(kol2 | ka2 | ki2);    // kandidat baris berikutnya
      if (calon != 0) cari(i + 1, calon, kol2, ka2, ki2);     // kosong = jalan buntu, tidak perlu turun
    } while (bebas != 0);
  }
};

// Batas lubang untuk memilih mesin simetri: lubang <= 2n (n = 12: 24 lubang). Diukur di bench (rencana v2 bagian 3.4):
// di atas batas ini pencarian langsung lebih cepat. Waktu mesin simetri hampir tetap, waktu pencarian langsung turun
// cepat ketika lubang bertambah; dengan mesin Normal v3 keduanya sama di sekitar 14, 16, 19, 25, 23 lubang untuk
// n = 8, 9, 10, 11, 12.
#ifndef AMBANG
#define AMBANG(n) (2 * (n))
#endif
#ifndef PAKSA
#define PAKSA 0
#endif

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  Hasil hasil;
  if (n < 1 || n > 16 || (int)grid.size() != n) return hasil;   // di luar ukuran yang didukung
  DataLubang d;                                   // papan lubang untuk mesin simetri
  d.hasil = &hasil;
  d.n = n;
  unsigned lubangBaris[16], lubangKolom[16];      // bit c dari lubangBaris[r] = bit r dari lubangKolom[c] = 1 jika (r, c) lubang
  for (int c = 0; c < n; ++c) lubangKolom[c] = 0;
  int lubang = 0;
  unsigned batas = 1;                             // batas atas banyak solusi: hasil kali banyak kandidat per baris
  for (int r = 0; r < n; ++r) {
    if ((int)grid[r].size() != n) return hasil;
    unsigned m = 0;
    for (int c = 0; c < n; ++c)
      if (grid[r][c] == 'H') {
        m |= 1u << c;
        lubangKolom[c] |= 1u << r;
      }
    lubangBaris[r] = m;
    d.lubang[r] = (unsigned short)m;
    lubang += __builtin_popcount(m);
    if (batas < 65536u) batas *= (unsigned)__builtin_popcount(((1u << n) - 1) & ~m);
  }
  // Pesan tempat dengan batas atas (maks 2^16): bagian yang tidak terpakai tidak pernah ditulis, jadi tidak dihitung.
  // Batas 0 = ada baris penuh lubang: tidak ada solusi.
  if (batas == 0) return hasil;
  hasil.reserve(batas < 65536u ? batas : 65536u);
  if (PAKSA == 1 || (PAKSA == 0 && lubang <= AMBANG(n))) {
    enumerasi<SaringLubang>(&d, n);
    return hasil;
  }
  // Pencarian langsung. Pilih arah: lubang di baris-baris awal memangkas pohon paling banyak, jadi pilih arah dengan skor
  // terbesar, skor = jumlah (banyak lubang di baris i papan yang dicari) * (n - i). Terukur rata-rata 18 % simpul lebih sedikit.
  int skor[4] = {0, 0, 0, 0};
  for (int q = 0; q < n; ++q) {
    int hb = __builtin_popcount(lubangBaris[q]), hk = __builtin_popcount(lubangKolom[q]);
    skor[0] += hb * (n - q);                      // asli: baris q dicari di urutan ke-q
    skor[1] += hb * (q + 1);                      // dibalik: baris q dicari di urutan ke-(n-1-q)
    skor[2] += hk * (n - q);                      // ditranspos: kolom q menjadi baris q
    skor[3] += hk * (q + 1);                      // ditranspos lalu dibalik: kolom q menjadi baris n-1-q
  }
  Langsung p;
  p.hasil = &hasil;
  p.n = n;
  p.arah = 0;
  for (int a = 1; a < 4; ++a)
    if (skor[a] > skor[p.arah]) p.arah = a;
  for (int i = 0; i < n; ++i) {
    unsigned m = p.arah == 0 ? lubangBaris[i] : p.arah == 1 ? lubangBaris[n - 1 - i]
               : p.arah == 2 ? lubangKolom[i] : lubangKolom[n - 1 - i];
    p.boleh[i] = (unsigned short)(((1u << n) - 1) & ~m);
    if (p.boleh[i] == 0) return hasil;            // satu kolom penuh lubang: tidak ada solusi
  }
  if (n == 1) {                                   // papan 1x1 dengan satu sel bebas
    p.kolom[0] = 0;
    p.simpan();
  } else {
    p.cari(0, p.boleh[0], 0, 0, 0);
  }
  return hasil;
}
