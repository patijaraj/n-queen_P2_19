// Solver N-Queens kasus Pre-placed v4, varian CEPAT-B (cadangan Fastest): sama dengan preplaced-v4-cepat.cpp, hanya Mesin2
// dibuat untuk N 4..16 (seperti v3). Isi jawaban sama; yang berbeda hanya susunan kode mesin (lihat rencana v4).
#include "nqueens.h"

// IDE. Ratu terkunci di (r, c) menyerang kolom c dan dua diagonalnya. Diagonal disimpan ABSOLUT sebagai nomor bit:
//   d1 = bit (r + c)          (diagonal "/" : r + c sama di sepanjang diagonal)
//   d2 = bit (c - r + n - 1)  (diagonal "\" : c - r sama di sepanjang diagonal)
// Sel (j, x) diserang kalau kolom x terpakai, bit (j + x) ada di d1, atau bit (x - j + n - 1) ada di d2. Jadi kandidat
// baris j = ~(kol | (d1 >> j) | (d2 >> (n - 1 - j))). Praproses ratu terkunci cukup tiga OR per ratu.
//   JALUR RINGAN (kurang dari 7 baris kosong; semua test kecil): pencarian iteratif pada baris kosong saja, di dalam fungsi
//     ini sendiri, tanpa panggilan fungsi lain kecuali alokasi vector. Di papan seperti ini waktunya ditentukan biaya
//     tetap (kode dan memori yang disentuh), bukan banyak simpul, jadi kodenya dibuat sependek mungkin.
//   JALUR BERAT (7 baris kosong atau lebih, 4 <= n <= 16): fungsi berat() memilih salah satu dari 4 ARAH papan (asli,
//     dibalik atas-bawah, ditranspos, ditranspos lalu dibalik) yang memangkas pohon paling banyak, lalu Mesin2<N>
//     (template pada N: rekursi menjadi loop bersarang, cek dini baris terakhir, rumus tertutup dua baris terakhir).
// Kedua jalur menghasilkan himpunan solusi yang sama (semua penempatan sah yang memuat ratu terkunci); aturan pilih hanya
// soal waktu.
typedef unsigned long long u64;
typedef std::vector<std::vector<int>> Hasil;

// Iterator maju yang mengurai jalur (4 bit per baris, baris 0 di 4 bit terbawah) menjadi kolom baris 0, 1, 2, ...
// Dipakai untuk membuat vector<int> solusi langsung dari jalur: vector(iterator awal, iterator akhir) memesan n angka lalu
// mengisinya satu per satu, tanpa mengisi nol lebih dulu.
struct UraiJalur {
  typedef std::forward_iterator_tag iterator_category;
  typedef int value_type;
  typedef std::ptrdiff_t difference_type;
  typedef const int* pointer;
  typedef int reference;
  u64 t;   // sisa jalur yang belum diurai
  int i;   // nomor baris; iterator akhir = {0, n}
  int operator*() const { return (int)(t & 15u); }
  UraiJalur& operator++() { t >>= 4; ++i; return *this; }
  UraiJalur operator++(int) { UraiJalur s = *this; ++*this; return s; }
  bool operator==(const UraiJalur& o) const { return i == o.i; }
  bool operator!=(const UraiJalur& o) const { return i != o.i; }
};

// ================================================ Jalur berat: Mesin2 ================================================
// boleh[] = kolom yang boleh di setiap baris papan yang DICARI (sudah diputar sesuai arah).
struct Data2 {
  Hasil* hasil;
  int arah;                  // 0 asli, 1 dibalik atas-bawah, 2 ditranspos, 3 ditranspos lalu dibalik atas-bawah
  unsigned boleh[16];
};

// Jalur di mesin 2: 4 bit per baris, baris 0 papan yang dicari di 4 bit TERATAS (baris N-1 di 4 bit terbawah).
// Jalur diubah dulu ke "asli" (4 bit ke-r = kolom ratu baris r papan asli), lalu vector dibuat dari iterator.
// noinline + banyak pemanggil: kode pembuatan vector cukup ada sekali per N.
template <int N>
__attribute__((noinline)) void keluarkan2(Data2* d, u64 t) {
  const int arah = d->arah;
  u64 asli = 0;
  if (arah == 1) asli = t;                         // baris dicari i = baris asli N-1-i: urutan 4 bit sudah cocok
  else if (arah == 0) { for (int i = N - 1; i >= 0; --i, t >>= 4) asli |= (t & 15u) << (4 * i); }      // (i, k) = asli (i, k)
  else if (arah == 2) { for (int i = N - 1; i >= 0; --i, t >>= 4) asli |= (u64)i << (4 * (t & 15u)); } // (i, k) = asli (k, i)
  else { for (int i = 0; i < N; ++i, t >>= 4) asli |= (u64)i << (4 * (t & 15u)); }  // (N-1-i, k) = asli (k, i)
  d->hasil->emplace_back(UraiJalur{asli, 0}, UraiJalur{0, N});
}

template <int N>
struct Mesin2 {
  static constexpr unsigned penuh = (1u << N) - 1;
  // Baris R sedang diisi dari kandidat `bebas`. kol/ka/ki: kolom dan diagonal (relatif, digeser 1 bit per baris).
  template <int R>
  static void cari(Data2* d, unsigned bebas, unsigned kol, unsigned ka, unsigned ki, u64 jalur) {
    constexpr int r1 = R + 1;
    if constexpr (r1 == N - 2) {
      // Dua baris terakhir dan dua kolom kosong x < y: cukup cek dua kemungkinan (x lalu y, atau y lalu x).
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
          if (ok1) keluarkan2<N>(d, (((j2 << 4) | cx) << 4) | cy);
          if (ok2) keluarkan2<N>(d, (((j2 << 4) | cy) << 4) | cx);
        }
      } while (bebas != 0);
    } else {
      constexpr int jarak = N - 1 - r1;              // jarak baris r1 ke baris terakhir
      do {
        unsigned bit = bebas & (0u - bebas);
        bebas ^= bit;
        unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
        unsigned calon = d->boleh[r1] & ~(kol2 | ka2 | ki2);     // kandidat baris berikutnya
        if (calon == 0) continue;
        // Cek dini: baris terakhir harus masih punya sel yang tidak diserang.
        if ((d->boleh[N - 1] & ~(kol2 | (ka2 << jarak) | (ki2 >> jarak))) == 0) continue;
        cari<r1>(d, calon, kol2, ka2, ki2, (jalur << 4) | (u64)__builtin_ctz(bit));
      } while (bebas != 0);
    }
  }
};

void jalankan2(Data2* d, int n) {                  // n = 4..16
  switch (n) {
    case 4: Mesin2<4>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 5: Mesin2<5>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 6: Mesin2<6>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 7: Mesin2<7>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 8: Mesin2<8>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 9: Mesin2<9>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 10: Mesin2<10>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 11: Mesin2<11>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 12: Mesin2<12>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 13: Mesin2<13>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 14: Mesin2<14>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 15: Mesin2<15>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    case 16: Mesin2<16>::cari<0>(d, d->boleh[0], 0, 0, 0, 0); break;
    default: break;
  }
}

// Papan berat. Masukan = keadaan sesudah ratu terkunci dipasang (lihat solvePreplaced), ditambah d2r (diagonal "\" dengan
// nomor bit r - c + n - 1) dan jalurKolom (4 bit ke-c = baris ratu terkunci di kolom c) untuk mask per kolom.
// noinline + DUA pemanggil: Binaryen menyalin fungsi yang pemanggilnya hanya satu ke dalam pemanggilnya (noinline diabaikan),
// sehingga seluruh Mesin2 ikut masuk ke nq_solve dan jalur ringan berjalan di dalam fungsi raksasa (terukur lebih lambat).
__attribute__((noinline)) void berat(Hasil* hasil, int n, unsigned sisa, unsigned kol, unsigned d1, unsigned d2, u64 jalur,
                                     unsigned d2r, u64 jalurKolom) {
  const unsigned penuh = (1u << n) - 1;
  Data2 d;
  d.hasil = hasil;
  d.arah = 0;
  // boleh[j] = kandidat baris kosong j, atau kolom ratu terkunci di baris j.
  for (int j = 0; j < n; ++j)
    d.boleh[j] = ((sisa >> j) & 1u) ? ~(kol | (d1 >> j) | (d2 >> (n - 1 - j))) & penuh : 1u << ((jalur >> (4 * j)) & 15u);
  // bolehKolom[c]: bit r = 1 jika (r, c) boleh (papan ditranspos). Dihitung dengan rumus yang sama dari sisi kolom:
  // kolom c berisi ratu terkunci -> hanya barisnya; kolom bebas -> ~(baris terkunci | d1 >> c | d2r >> (n - 1 - c)).
  unsigned bolehKolom[16];
  const unsigned pakaiBaris = ~sisa & penuh;
  for (int c = 0; c < n; ++c)
    bolehKolom[c] = ((kol >> c) & 1u) ? 1u << ((jalurKolom >> (4 * c)) & 15u) : ~(pakaiBaris | (d1 >> c) | (d2r >> (n - 1 - c))) & penuh;
  // Pilih arah: sel terlarang di baris-baris awal memangkas pohon paling banyak. Skor = jumlah (sel terlarang di baris i
  // papan yang dicari) * (n - i); arah dengan skor terbesar dipakai.
  int skor[4] = {0, 0, 0, 0};
  for (int q = 0; q < n; ++q) {
    int tb = n - __builtin_popcount(d.boleh[q]), tk = n - __builtin_popcount(bolehKolom[q]);
    skor[0] += tb * (n - q);                       // asli: baris q dicari di urutan ke-q
    skor[1] += tb * (q + 1);                       // dibalik: baris q dicari di urutan ke-(n-1-q)
    skor[2] += tk * (n - q);                       // ditranspos: kolom q menjadi baris q
    skor[3] += tk * (q + 1);                       // ditranspos lalu dibalik: kolom q menjadi baris n-1-q
  }
  for (int a = 1; a < 4; ++a)
    if (skor[a] > skor[d.arah]) d.arah = a;
  if (d.arah == 1) {
    for (int i = 0; i < n / 2; ++i) {              // tukar baris i dan n-1-i
      unsigned t = d.boleh[i];
      d.boleh[i] = d.boleh[n - 1 - i];
      d.boleh[n - 1 - i] = t;
    }
  } else if (d.arah >= 2) {
    for (int i = 0; i < n; ++i) d.boleh[i] = bolehKolom[d.arah == 2 ? i : n - 1 - i];
  }
  if (d.boleh[0] == 0) return;                     // baris pertama yang dicari tanpa kandidat
  jalankan2(&d, n);
}

// ============================================== Pintu masuk dan jalur ringan ==============================================
std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  Hasil hasil;
  if (n < 1 || n > 16) return hasil;               // di luar ukuran yang didukung
  const unsigned penuh = (1u << n) - 1;
  unsigned sisa = penuh, kol = 0, d1 = 0, d2 = 0, d2r = 0;  // sisa: bit r = 1 jika baris r belum punya ratu
  u64 jalur = 0, jalurKolom = 0;                   // jalur: 4 bit ke-r = kolom ratu baris r
  for (const auto& q : preplaced) {
    int r = q.first, c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return hasil;   // ratu di luar papan: tidak ada solusi
    if (((sisa >> r) & 1u) == 0) {                 // baris ini sudah punya ratu terkunci
      if ((int)((jalur >> (4 * r)) & 15u) == c) continue;   // ratu yang sama ditulis dua kali: abaikan
      return hasil;                                // dua ratu di satu baris: tidak ada solusi
    }
    unsigned bit = 1u << c, e1 = 1u << (r + c), e2 = 1u << (c - r + n - 1);
    if (((kol & bit) | (d1 & e1) | (d2 & e2)) != 0) return hasil;   // saling serang dengan ratu terkunci lain
    kol |= bit;
    d1 |= e1;
    d2 |= e2;
    d2r |= 1u << (r - c + n - 1);                  // untuk jalur berat (mask per kolom)
    jalurKolom |= (u64)r << (4 * c);
    sisa &= ~(1u << r);
    jalur |= (u64)c << (4 * r);
  }
  if (sisa == 0) {                                 // semua baris terkunci (dan sah): tepat satu solusi
    hasil.reserve(1);
    if (n >= 4 && n <= 16) {                       // pemanggil kedua berat() (lihat komentar di atas berat)
      berat(&hasil, n, sisa, kol, d1, d2, jalur, d2r, jalurKolom);
      return hasil;
    }
    u64 t = jalur;
    hasil.emplace_back(n);                         // vector<int> berisi n angka 0, lalu diisi kolomnya
    int* v = hasil.back().data();
    for (int r = 0; r < n; ++r, t >>= 4) v[r] = (int)(t & 15u);
    return hasil;
  }
  if (__builtin_popcount(sisa) >= 7 && n >= 4 && n <= 16) {   // papan berat: ratusan sampai ribuan simpul
    hasil.reserve(1024);                           // cukup untuk semua papan uji; lebih dari itu vector tumbuh sendiri
    berat(&hasil, n, sisa, kol, d1, d2, jalur, d2r, jalurKolom);
    return hasil;
  }
  // Jalur ringan. Tempat yang dipesan tetapi tidak dipakai tidak pernah ditulis; lebih dari 8 solusi -> vector tumbuh.
  hasil.reserve(8);
  // Pencarian iteratif (tanpa rekursi) pada baris kosong, urut dari atas. tump[k] = sisa kandidat di tingkat k (bit 0..15)
  // dan nomor barisnya (bit 16..19). Turun = pasang ratu (OR); mundur = cabut ratu (XOR bit yang sama).
  unsigned tump[16];
  int k = 0;                                       // banyak tingkat di tumpukan
  int j = __builtin_ctz(sisa);                     // baris kosong yang sedang diisi
  unsigned bebas = ~(kol | (d1 >> j) | (d2 >> (n - 1 - j))) & penuh;   // kandidat baris j yang belum dicoba
  for (;;) {
    if (bebas == 0) {                              // tingkat ini habis: mundur satu tingkat
      if (k == 0) break;                           // tingkat teratas habis: pencarian selesai
      unsigned e = tump[--k];
      j = (int)(e >> 16);
      bebas = e & 0xFFFFu;
      int c = (int)((jalur >> (4 * j)) & 15u);    // ratu baris j dicabut
      kol ^= 1u << c;
      d1 ^= 1u << (j + c);
      d2 ^= 1u << (c - j + n - 1);
      jalur &= ~((u64)15u << (4 * j));
      sisa |= 1u << j;
      continue;
    }
    unsigned bit = bebas & (0u - bebas);           // kandidat terkecil
    bebas ^= bit;
    int c = __builtin_ctz(bit);
    unsigned s2 = sisa & (sisa - 1);               // baris kosong sesudah baris j
    if (s2 == 0) {                                 // baris kosong terakhir terisi: satu solusi
      u64 t = jalur | ((u64)c << (4 * j));
      hasil.emplace_back(n);                       // vector<int> berisi n angka 0, lalu diisi kolomnya
      int* v = hasil.back().data();
      for (int r = 0; r < n; ++r, t >>= 4) v[r] = (int)(t & 15u);
      continue;
    }
    tump[k++] = bebas | ((unsigned)j << 16);       // simpan sisa kandidat, lalu turun ke baris kosong berikutnya
    kol |= bit;
    d1 |= 1u << (j + c);
    d2 |= 1u << (c - j + n - 1);
    jalur |= (u64)c << (4 * j);
    sisa = s2;
    j = __builtin_ctz(sisa);
    bebas = ~(kol | (d1 >> j) | (d2 >> (n - 1 - j))) & penuh;
  }
  return hasil;
}
