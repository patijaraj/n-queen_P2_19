// Solver N-Queens kasus Pre-placed v2, varian CEPAT (untuk papan Fastest): satu kali pencarian, hasil dipesan dengan batas atas.
#include "nqueens.h"

// IDE. Setiap baris punya daftar kolom yang BOLEH ditempati ratu (bitmask boleh[r]). Ratu terkunci di (r, c) membuat
// baris r hanya boleh di kolom c, dan semua sel yang diserangnya (kolom c dan dua diagonalnya, di atas maupun di bawah r)
// dicoret dari baris lain sebelum pencarian. Lalu backtracking baris demi baris dengan bitmask seperti solver Normal;
// ratu terkunci "ditemukan ulang" sebagai satu-satunya kandidat di barisnya.
typedef std::vector<std::vector<int>> Hasil;

// Struct menyimpan data yang sama untuk seluruh pencarian, supaya fungsi rekursif cukup 6 argumen (this + 5). Di WASM
// (V8, x64) argumen yang sedikit tetap di register; versi dengan 9-12 argumen terukur 25-60 % lebih lambat.
// Papan boleh dicari dalam salah satu dari 4 ARAH (lihat solvePreplaced); solusinya diubah balik ke papan asli di simpan().
struct Pencari {
  Hasil* hasil;                 // tempat menyimpan solusi
  int n;                        // ukuran papan
  int arah;                     // 0 asli, 1 dibalik atas-bawah, 2 ditranspos, 3 ditranspos lalu dibalik atas-bawah
  unsigned short boleh[16];     // boleh[i]: bit j = 1 jika ratu boleh berdiri di sel (i, j) papan yang DICARI
  signed char kolom[16];        // kolom[i] = kolom ratu baris i (papan yang dicari) pada solusi yang sedang dibangun

  // Menuliskan solusi di kolom[] sebagai solusi papan asli. emplace_back() tanpa argumen lalu resize(n): emplace_back(n)
  // menerima n lewat referensi sehingga n ditulis ke stack. noinline + dua pemanggil (cari dan papan 1x1): isi
  // emplace_back tidak disalin ke dalam cari().
  __attribute__((noinline)) void simpan() {
    hasil->emplace_back();
    std::vector<int>& v = hasil->back();
    v.resize(n);
    if (arah == 0) for (int i = 0; i < n; ++i) v[i] = kolom[i];               // sel (i, k) = sel asli (i, k)
    else if (arah == 1) for (int i = 0; i < n; ++i) v[n - 1 - i] = kolom[i];  // sel (i, k) = sel asli (n-1-i, k)
    else if (arah == 2) for (int i = 0; i < n; ++i) v[kolom[i]] = i;          // sel (i, k) = sel asli (k, i)
    else for (int i = 0; i < n; ++i) v[kolom[i]] = n - 1 - i;                 // sel (i, k) = sel asli (k, n-1-i)
  }

  // Baris r punya kandidat `bebas` (pemanggil menjamin tidak kosong). Dicoba satu per satu.
  //   kol : bit c = 1 jika kolom c sudah dipakai ratu di atas
  //   ka  : bit c = 1 jika (r, c) diserang diagonal yang turun ke kanan
  //   ki  : bit c = 1 jika (r, c) diserang diagonal yang turun ke kiri
  void cari(int r, unsigned bebas, unsigned kol, unsigned ka, unsigned ki) {
    do {
      unsigned bit = bebas & (0u - bebas);        // kandidat terkecil
      bebas ^= bit;
      kolom[r] = (signed char)__builtin_ctz(bit);
      if (r + 1 == n) {                           // baris terakhir terisi: satu solusi
        simpan();
        continue;
      }
      unsigned kol2 = kol | bit, ka2 = (ka | bit) << 1, ki2 = (ki | bit) >> 1;
      unsigned calon = boleh[r + 1] & ~(kol2 | ka2 | ki2);    // kandidat baris berikutnya
      if (calon != 0) cari(r + 1, calon, kol2, ka2, ki2);     // kosong = jalan buntu, tidak perlu turun
    } while (bebas != 0);
  }
};

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  Hasil hasil;
  if (n < 1 || n > 16) return hasil;              // di luar ukuran yang didukung
  Pencari p;
  p.hasil = &hasil;
  p.n = n;
  p.arah = 0;
  unsigned penuh = (1u << n) - 1;
  for (int r = 0; r < n; ++r) p.boleh[r] = (unsigned short)penuh;   // awalnya semua sel boleh
  for (const auto& q : preplaced) {
    int r = q.first, c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return hasil;   // ratu di luar papan: tidak ada solusi
    unsigned bit = 1u << c;
    if ((p.boleh[r] & bit) == 0) return hasil;              // bentrok dengan ratu terkunci lain: tidak ada solusi
    for (int j = 0; j < n; ++j) {                           // coret kolom c dan kedua diagonal dari semua baris
      int jarak = j > r ? j - r : r - j;
      p.boleh[j] &= (unsigned short)~(bit | (bit << jarak) | (bit >> jarak));
    }
    p.boleh[r] = (unsigned short)bit;                       // baris r hanya boleh di kolom c
  }
  // Batas atas banyak solusi: setiap solusi memilih satu kandidat per baris, jadi paling banyak hasil kali banyak kandidat
  // semua baris (dibatasi 2^16). Tempat yang dipesan tetapi tidak dipakai tidak pernah ditulis, jadi tidak dihitung memori.
  unsigned batas = 1;
  for (int r = 0; r < n && batas < 65536u; ++r) batas *= (unsigned)__builtin_popcount(p.boleh[r]);
  if (batas == 0) return hasil;                   // ada baris tanpa kandidat: tidak ada solusi
  hasil.reserve(batas < 65536u ? batas : 65536u);
  // Papan yang pohonnya bisa besar (batas >= 2^12): pilih arah pencarian. Sel terlarang di baris-baris awal memangkas pohon
  // paling banyak, jadi pilih arah dengan skor terbesar, skor = jumlah (sel terlarang di baris i papan yang dicari) * (n - i).
  // Terukur rata-rata 25-33 % simpul lebih sedikit di N = 11..12, P = 1..4. Papan kecil dilewati supaya tidak menambah waktu.
  if (batas >= 4096u) {
    unsigned short bolehKolom[16];                // bolehKolom[c]: bit r = 1 jika (r, c) boleh (papan ditranspos)
    for (int c = 0; c < n; ++c) {
      unsigned m = 0;
      for (int r = 0; r < n; ++r) m |= ((p.boleh[r] >> c) & 1u) << r;
      bolehKolom[c] = (unsigned short)m;
    }
    int skor[4] = {0, 0, 0, 0};
    for (int q = 0; q < n; ++q) {
      int tb = n - __builtin_popcount(p.boleh[q]), tk = n - __builtin_popcount(bolehKolom[q]);
      skor[0] += tb * (n - q);                    // asli: baris q dicari di urutan ke-q
      skor[1] += tb * (q + 1);                    // dibalik: baris q dicari di urutan ke-(n-1-q)
      skor[2] += tk * (n - q);                    // ditranspos: kolom q menjadi baris q
      skor[3] += tk * (q + 1);                    // ditranspos lalu dibalik: kolom q menjadi baris n-1-q
    }
    for (int a = 1; a < 4; ++a)
      if (skor[a] > skor[p.arah]) p.arah = a;
    if (p.arah == 1)
      for (int i = 0; i < n / 2; ++i) {           // tukar baris i dan n-1-i
        unsigned short t = p.boleh[i];
        p.boleh[i] = p.boleh[n - 1 - i];
        p.boleh[n - 1 - i] = t;
      }
    else if (p.arah >= 2)
      for (int i = 0; i < n; ++i) p.boleh[i] = bolehKolom[p.arah == 2 ? i : n - 1 - i];
  }
  if (p.boleh[0] == 0) return hasil;              // baris pertama yang dicari tanpa kandidat (mis. kolom asli tertutup)
  if (n == 1) {                                   // papan 1x1: tidak ada baris berikutnya
    p.kolom[0] = 0;
    p.simpan();
  } else {
    p.cari(0, p.boleh[0], 0, 0, 0);
  }
  return hasil;
}
