// Solver N-Queens kasus Pre-placed, varian HEMAT: hitung dulu, pesan tempat yang pas, baru isi.
#include "nqueens.h"

// Mencari semua solusi N-Queens di papan yang setiap barisnya punya daftar kolom yang boleh ditempati ratu.
// Kasus Holes: kolom lubang tidak boleh. Kasus Pre-placed: baris ratu terkunci hanya boleh di kolom ratu itu,
// dan sel yang diserang ratu terkunci sudah dicoret dari baris lain.
// Satu struct menyimpan semua data pencarian, karena variabel global dilarang.
struct Pencari {
  int n;                                  // ukuran papan
  unsigned short boleh[16];               // boleh[r]: bit c = 1 jika ratu boleh berdiri di (r, c)
  signed char kolom[16];                  // kolom[r] = kolom ratu baris r pada solusi yang sedang dibangun
  bool cermin;                            // true: setiap solusi yang ketemu juga disimpan cerminnya
  int jumlah;                             // banyaknya solusi yang sudah ditemukan
  std::vector<std::vector<int>>* hasil;   // tempat menyimpan solusi; nullptr = hanya menghitung

  // Mencatat solusi di kolom[] (dan cerminnya). noinline + dipanggil dari dua tempat: supaya compiler tidak
  // menyalin isi emplace_back ke dalam cari(). Fungsi cari() yang kecil terukur ±1,4x lebih cepat.
  __attribute__((noinline)) void simpan() {
    jumlah += cermin ? 2 : 1;
    if (hasil == nullptr) return;                        // lintasan hitung: tidak perlu membuat vector
    hasil->emplace_back(kolom, kolom + n);               // vector<int> berisi tepat n angka
    if (cermin) {
      signed char balik[16];
      for (int r = 0; r < n; ++r) balik[r] = (signed char)(n - 1 - kolom[r]);   // kolom c menjadi n-1-c
      hasil->emplace_back(balik, balik + n);
    }
  }

  // Baris r punya kolom kandidat `bebas` (pemanggil menjamin tidak kosong). Dicoba satu per satu.
  //   kol   : bit c = 1 jika kolom c sudah dipakai ratu di atas
  //   kanan : bit c = 1 jika (r, c) diserang diagonal yang turun ke kanan
  //   kiri  : bit c = 1 jika (r, c) diserang diagonal yang turun ke kiri
  void cari(int r, unsigned bebas, unsigned kol, unsigned kanan, unsigned kiri) {
    do {
      unsigned bit = bebas & (0u - bebas);               // kolom kandidat terkecil
      bebas ^= bit;                                      // coret dari daftar
      kolom[r] = (signed char)__builtin_ctz(bit);
      if (r + 1 == n) {                                  // baris terakhir terisi: satu solusi
        simpan();
        continue;
      }
      unsigned kol2 = kol | bit, kanan2 = (kanan | bit) << 1, kiri2 = (kiri | bit) >> 1;
      unsigned calon = boleh[r + 1] & ~(kol2 | kanan2 | kiri2);   // kandidat baris berikutnya
      if (calon != 0) cari(r + 1, calon, kol2, kanan2, kiri2);    // kosong = jalan buntu, tidak perlu turun
    } while (bebas != 0);
  }

  // Menjalankan pencarian dari baris 0. Simetri cermin dipakai kalau papan sama persis dengan cerminnya.
  void cariSemua() {
    jumlah = 0;
    cermin = false;
    if (n == 1) {                                        // papan 1x1: tidak ada baris berikutnya
      if (boleh[0] & 1u) { kolom[0] = 0; simpan(); }
      return;
    }
    bool simetris = true;
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n / 2; ++c)
        if (((boleh[r] >> c) & 1u) != ((boleh[r] >> (n - 1 - c)) & 1u)) simetris = false;
    if (!simetris) {
      if (boleh[0] != 0) cari(0, boleh[0], 0, 0, 0);
      return;
    }
    cermin = true;
    int tengah = n / 2;
    unsigned kiriSaja = (1u << tengah) - 1;              // kolom 0..tengah-1
    // 1) Ratu baris 0 di separuh kiri. Cerminnya mengisi separuh kanan.
    if ((boleh[0] & kiriSaja) != 0) cari(0, boleh[0] & kiriSaja, 0, 0, 0);
    // 2) n ganjil dan ratu baris 0 tepat di tengah: pembedanya baris 1, cukup cari ratu baris 1 di separuh kiri.
    if (n % 2 == 1 && ((boleh[0] >> tengah) & 1u)) {
      unsigned bit = 1u << tengah;
      kolom[0] = (signed char)tengah;
      unsigned calon = boleh[1] & ~(bit | (bit << 1) | (bit >> 1)) & kiriSaja;
      if (calon != 0) cari(1, calon, bit, bit << 1, bit >> 1);
    }
  }

  // Batas atas banyak solusi: setiap solusi memilih satu kandidat per baris, jadi paling banyak hasil kali
  // banyak kandidat semua baris. Dibatasi `plafon` supaya pesanan memori tidak raksasa.
  unsigned batasAtas(unsigned plafon) {
    unsigned b = 1;
    for (int r = 0; r < n; ++r) {
      b *= (unsigned)__builtin_popcount(boleh[r]);
      if (b > plafon) return plafon;
    }
    return b;
  }
};

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  std::vector<std::vector<int>> hasil;
  if (n < 1 || n > 16) return hasil;                     // di luar ukuran yang didukung
  Pencari p;
  p.n = n;
  for (int r = 0; r < n; ++r) p.boleh[r] = (unsigned short)((1u << n) - 1);   // awalnya semua sel boleh
  for (const auto& q : preplaced) {
    int r = q.first, c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return hasil;       // ratu di luar papan: tidak ada solusi
    unsigned bit = 1u << c;
    if ((p.boleh[r] & bit) == 0) return hasil;                  // bentrok dengan ratu terkunci lain: tidak ada solusi
    for (int j = 0; j < n; ++j) {                               // coret kolom c dan kedua diagonal dari semua baris
      int jarak = j > r ? j - r : r - j;
      p.boleh[j] &= (unsigned short)~(bit | (bit << jarak) | (bit >> jarak));
    }
    p.boleh[r] = (unsigned short)bit;                           // baris r hanya boleh di kolom c
  }
  p.hasil = nullptr;                      // lintasan 1: hanya menghitung
  p.cariSemua();
  hasil.reserve(p.jumlah);                // pesan tempat tepat sebanyak solusi
  p.hasil = &hasil;                       // lintasan 2: isi solusinya
  p.cariSemua();
  return hasil;
}
