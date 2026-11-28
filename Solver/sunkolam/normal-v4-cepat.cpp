// Solver N-Queens kasus Normal v4, varian CEPAT: simetri 8 arah dengan wakil "jarak sudut terbesar", cek dini baris
// terakhir, dua baris terakhir tanpa percabangan, dan ukuran papan / kolom ratu baris 0 / baris sebagai parameter template.
// Beda dengan v3: (1) untuk N ganjil, kelas "ratu baris 0 di kolom tengah" hanya mencari ratu baris 1 di setengah kiri
// (cermin kiri-kanan diputuskan di baris 1, bukan di daun), sehingga kelas terbesar N = 11 tinggal separuh;
// (2) setiap vector solusi dibuat langsung dari array lokal berisi N angka (sekali alokasi, tanpa isi-nol lebih dulu).
#include "nqueens.h"

// IDE. Setiap solusi punya 8 bayangan (diputar 0/90/180/270 derajat, masing-masing bisa dicerminkan), dan semuanya juga
// solusi. Pencarian hanya mencari SATU wakil dari setiap kelompok bayangan, lalu menuliskan semua bayangan wakil itu.
// Setiap tepi papan memuat tepat satu ratu. "Jarak sudut" ratu tepi = jarak ke sudut terdekat di tepi itu:
//   ratu baris 0 di kolom a  -> min(a, n-1-a)        ratu kolom 0 di baris c    -> min(c, n-1-c)
//   ratu baris n-1 di kolom b -> min(b, n-1-b)       ratu kolom n-1 di baris d  -> min(d, n-1-d)
// Setiap bayangan memindahkan salah satu tepi ke baris 0. WAKIL = bayangan yang ratu baris 0-nya punya jarak sudut
// TERBESAR di antara keempat tepi, dengan a <= n-1-a (setengah kiri); kalau seri, yang terkecil secara leksikografis.
// Akibatnya, untuk wakil dengan ratu baris 0 di kolom A, ketiga tepi lain berjarak sudut <= A:
//   - ratu kolom 0 dan kolom n-1 hanya boleh di baris 0..A atau n-1-A..n-1, jadi dilarang di baris A+1..n-2-A;
//   - ratu baris n-1 hanya boleh di kolom 0..A atau n-1-A..n-1 ("zona").
// Syarat zona baris terakhir dipakai sejak awal: setiap simpul memastikan baris terakhir masih punya sel aman di zona.
// Dibanding v2 (wakil = jarak sudut TERKECIL, cara Takaken), percobaan di N = 12 turun dari 196 ribu ke 121 ribu.
// N GANJIL, A = kolom tengah (N-1)/2: cermin kiri-kanan H juga punya ratu baris 0 di kolom A. Ratu baris 1 tidak mungkin
// di kolom A, jadi di antara P dan H yang lebih kecil secara leksikografis adalah yang ratu baris 1-nya di kiri tengah.
// Karena itu baris 1 cukup dicari di kolom 0..A-1. Percobaan N = 11 turun dari 29.880 ke 23.496 (N = 9: 1.615 -> 1.241).
//
// PENYIMPANAN SEMENTARA. Kolom ratu baris 0..n-1 disimpan di satu angka 64-bit `jalur`, 4 bit per baris, baris 0 di
// bagian paling kiri (contoh n = 4, kolom 1,3,0,2 -> 0x1302), jadi urutan leksikografis = urutan angka. Semua data
// pencarian lewat argumen fungsi (tidak ada struct/array), jadi pencarian tidak menulis satu byte pun ke memori.
//
// TEMPLATE. N (ukuran papan), A (kolom ratu baris 0), dan R (baris yang sedang diisi) dijadikan parameter template, jadi
// untuk setiap (N, A, R) compiler membuat salinan fungsi dengan semua mask, geseran, dan pengecekan baris sebagai
// konstanta (hasilnya loop bersarang tanpa rekursi). Tidak ada yang dicari saat compile: template hanya menyalin kode;
// semua penempatan ratu tetap dicari saat program berjalan.
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// Menambahkan satu solusi (dalam bentuk jalur) ke hasil sebagai vector<int> berisi tepat N angka.
// Kolom setiap baris dibongkar dulu ke array lokal b, lalu vector dibuat langsung dari b..b+N: satu alokasi, N angka
// disalin sekali (emplace_back(N) di v3 mengisi nol dulu baru menimpa). Array b ada di stack; papan Fastest tidak
// menilai memori, dan b hanya 4N byte.
// noinline: dipanggil dari 8 tempat di daun(); kode pembuatan vector cukup ada sekali.
template <int N>
__attribute__((noinline)) void keluarkan(Hasil* hasil, u64 t) {
  int b[N];
  for (int r = N - 1; r >= 0; --r) {              // 4 bit paling kanan = baris terakhir
    b[r] = (int)(t & 15u);
    t >>= 4;
  }
  hasil->emplace_back(b, b + N);                  // vector<int> berisi salinan b[0..N-1]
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

// ---- ANTARMUKA SARING (dipakai ulang oleh solver Holes) --------------------------------------------------------------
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
  // kolom tengah (N ganjil); sejak v4 pencarian sudah menjamin P < H di kasus itu, cek H tetap ada sebagai pengaman.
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
    constexpr unsigned izinSisi = ((barisTengah >> r1) & 1u) ? (penuh & ~sisi) : penuh;   // kolom sisi dilarang?
    // N ganjil dan A kolom tengah: ratu baris 1 hanya di kolom 0..A-1 (lihat IDE di atas). R = 0 berarti anak = baris 1.
    constexpr unsigned izin = (R == 0 && 2 * A == N - 1) ? (izinSisi & ((1u << A) - 1)) : izinSisi;   // boleh di baris r1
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
