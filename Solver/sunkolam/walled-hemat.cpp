// Solver N-Queens kasus Walled, varian HEMAT (untuk peringkat Lightest). Tim Sun Kolam.
//
// Branch and bound per segmen. Segmen = potongan garis (baris, kolom, diagonal) di antara dua dinding;
// satu segmen paling banyak berisi satu ratu. Di setiap simpul:
//   - batas atas = ratu terpasang + min(banyak segmen hidup tiap jenis garis);
//   - cabang pada segmen dengan sel hidup paling sedikit (MRV), dari jenis yang batasnya paling ketat;
//   - cabang mati jika ada sel yang sudah dilewati tetapi tidak mungkin diserang lagi (papan tidak maksimal).
// Fase 1 mencari jumlah ratu maksimum M. Fase 2 menghitung papan dengan M ratu, lalu memori hasil
// dipesan pas, lalu fase 3 mengulang fase 2 sambil menyimpan papan.
#include "nqueens.h"

// Jenis garis: 0 = baris, 1 = kolom, 2 = diagonal "\" (turun ke kanan), 3 = diagonal "/" (turun ke kiri).
// Satu garis disimpan sebagai masker 12 bit. Baris r: bit c. Kolom c, diagonal "\" (c-r+n-1), diagonal "/" (r+c): bit r.
// Sel ditulis sebagai satu angka id = r*12 + c.
struct PencariWalled {
  int n;
  int banyakGaris[4];             // baris dan kolom: n, diagonal: 2n-1
  unsigned short bebas[4][23];    // sel bukan dinding (tetap)
  unsigned short hidup[4][23];    // sel yang masih boleh diberi ratu
  unsigned short adaRatu[4][23];  // sel yang berisi ratu
  int segHidup[4];                // banyak segmen yang masih punya sel hidup, per jenis
  unsigned char status[144];      // 0 hidup, 1 berisi ratu atau diserang, 2 dikecualikan (harus diserang nanti)
  unsigned char tumpukan[144];    // sel yang dimatikan, untuk dikembalikan saat mundur
  int puncak;                     // banyak isi tumpukan
  bool gagal;                     // ada sel dikecualikan yang tidak mungkin diserang lagi
  int terbaik;                    // fase 1: ratu terbanyak sejauh ini; sesudah fase 1: M (maksimum)
  int jumlahPapan;                // banyak papan dengan M ratu yang sudah dicatat
  unsigned char ratu[144];        // id sel ratu pada papan yang sedang dibangun
  std::vector<std::vector<std::pair<int, int>>>* hasil;  // nullptr = hanya menghitung

  int garis(int t, int r, int c) const {
    if (t == 0) return r;
    if (t == 1) return c;
    if (t == 2) return c - r + n - 1;
    return r + c;
  }
  static int posisi(int t, int r, int c) { return t == 0 ? c : r; }
  int selDari(int t, int g, int b) const {  // id sel untuk bit b pada garis g jenis t
    if (t == 0) return g * 12 + b;
    if (t == 1) return b * 12 + g;
    if (t == 2) return b * 12 + (g + b - (n - 1));
    return b * 12 + (g - b);
  }
  // Segmen di masker F yang memuat bit b: rangkaian bit 1 berurutan di sekitar b.
  static unsigned segmenDari(unsigned F, int b) {
    unsigned nolDiBawah = ~F & ((1u << b) - 1);                       // dinding (bit 0) di bawah b
    int awal = nolDiBawah ? 32 - __builtin_clz(nolDiBawah) : 0;       // bit pertama segmen
    unsigned atas = F & ~((1u << awal) - 1);
    return atas & ~(atas + (1u << awal));                             // penjumlahan menghapus rangkaian itu
  }

  // Sel y yang dikecualikan masih bisa diserang jika salah satu dari 4 segmennya berisi ratu atau masih punya sel hidup.
  bool masihBisaDiserang(int id) const {
    int r = id / 12, c = id % 12;
    for (int t = 0; t < 4; ++t) {
      int g = garis(t, r, c);
      unsigned s = segmenDari(bebas[t][g], posisi(t, r, c));
      if ((adaRatu[t][g] | hidup[t][g]) & s) return true;
    }
    return false;
  }
  // Segmen s baru saja kehilangan sel hidup terakhirnya dan tidak berisi ratu: periksa sel dikecualikan di dalamnya.
  void periksaSegmenMati(int t, int g, unsigned s) {
    while (s) {
      int id = selDari(t, g, __builtin_ctz(s));
      s &= s - 1;
      if (status[id] == 2 && !masihBisaDiserang(id)) {
        gagal = true;
        return;
      }
    }
  }
  void matikan(int id, unsigned char alasan) {
    int r = id / 12, c = id % 12;
    status[id] = alasan;
    tumpukan[puncak++] = (unsigned char)id;
    for (int t = 0; t < 4; ++t) {
      int g = garis(t, r, c), b = posisi(t, r, c);
      hidup[t][g] &= (unsigned short)~(1u << b);
      unsigned s = segmenDari(bebas[t][g], b);
      if ((hidup[t][g] & s) == 0) {  // segmen ini baru mati
        --segHidup[t];
        if ((adaRatu[t][g] & s) == 0) periksaSegmenMati(t, g, s);
      }
    }
  }
  void kembalikan(int sampai) {  // batalkan semua matikan() sejak tumpukan berisi `sampai`
    while (puncak > sampai) {
      int id = tumpukan[--puncak];
      int r = id / 12, c = id % 12;
      status[id] = 0;
      for (int t = 0; t < 4; ++t) {
        int g = garis(t, r, c), b = posisi(t, r, c);
        if ((hidup[t][g] & segmenDari(bebas[t][g], b)) == 0) ++segHidup[t];  // segmen hidup lagi
        hidup[t][g] |= (unsigned short)(1u << b);
      }
    }
  }
  void matikanSegmen(int t, int g, unsigned s, unsigned char alasan) {
    unsigned m = hidup[t][g] & s;
    while (m) {
      int id = selDari(t, g, __builtin_ctz(m));
      m &= m - 1;
      matikan(id, alasan);
    }
  }
  void pasang(int id) {  // ratu di id: semua sel hidup di 4 segmennya (termasuk id) mati
    int r = id / 12, c = id % 12;
    for (int t = 0; t < 4; ++t) adaRatu[t][garis(t, r, c)] |= (unsigned short)(1u << posisi(t, r, c));
    for (int t = 0; t < 4; ++t) {
      int g = garis(t, r, c);
      matikanSegmen(t, g, segmenDari(bebas[t][g], posisi(t, r, c)), 1);
    }
  }
  void lepas(int id) {
    int r = id / 12, c = id % 12;
    for (int t = 0; t < 4; ++t) adaRatu[t][garis(t, r, c)] &= (unsigned short)~(1u << posisi(t, r, c));
  }
  void catat(int k) {
    ++jumlahPapan;
    if (hasil == nullptr) return;
    hasil->emplace_back(k);  // papan berisi k pasangan (baris, kolom)
    std::vector<std::pair<int, int>>& papan = hasil->back();
    for (int i = 0; i < k; ++i) papan[i] = std::pair<int, int>(ratu[i] / 12, ratu[i] % 12);
  }

  // FASE 1: cari M (pangkas jika batas <= terbaik). FASE 2: kumpulkan papan dengan k == M (pangkas jika batas < M).
  template <int FASE>
  void cari(int k) {
    int t0 = 0;  // jenis dengan segmen hidup paling sedikit
    for (int t = 1; t < 4; ++t)
      if (segHidup[t] < segHidup[t0]) t0 = t;
    if (segHidup[t0] == 0) {  // tidak ada sel hidup lagi: papan selesai (dan maksimal)
      if (FASE == 1) {
        if (k > terbaik) terbaik = k;
      } else if (k == terbaik) {
        catat(k);
      }
      return;
    }
    int batas = k + segHidup[t0];
    if (FASE == 1 ? batas <= terbaik : batas < terbaik) return;
    // MRV: segmen jenis t0 dengan sel hidup paling sedikit
    int gPilih = 0, kecil = 99;
    unsigned sPilih = 0;
    for (int g = 0; g < banyakGaris[t0] && kecil > 1; ++g) {
      unsigned h = hidup[t0][g];
      while (h) {
        unsigned s = segmenDari(bebas[t0][g], __builtin_ctz(h));
        int jumlah = __builtin_popcount(h & s);
        if (jumlah < kecil) {
          kecil = jumlah;
          gPilih = g;
          sPilih = s;
          if (jumlah == 1) break;
        }
        h &= ~s;
      }
    }
    int simpanPuncak = puncak;
    // Cabang 1..: ratu di salah satu sel hidup segmen terpilih
    unsigned m = hidup[t0][gPilih] & sPilih;
    while (m) {
      int id = selDari(t0, gPilih, __builtin_ctz(m));
      m &= m - 1;
      ratu[k] = (unsigned char)id;
      pasang(id);
      if (!gagal) cari<FASE>(k + 1);
      gagal = false;
      kembalikan(simpanPuncak);
      lepas(id);
    }
    // Cabang terakhir: segmen terpilih dibiarkan kosong. Segmen jenis t0 berkurang tepat satu,
    // jadi batas anak = batas - 1 (atau kurang). Lewati jika itu pasti dipangkas.
    if (FASE == 1 ? batas - 1 > terbaik : batas - 1 >= terbaik) {
      matikanSegmen(t0, gPilih, sPilih, 2);
      if (!gagal) cari<FASE>(k);
      gagal = false;
      kembalikan(simpanPuncak);
    }
  }
};

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<std::pair<int, int>>> hasil;
  if (n < 1 || n > 12) return hasil;  // di luar ukuran yang didukung struct
  PencariWalled p;
  p.n = n;
  p.banyakGaris[0] = p.banyakGaris[1] = n;
  p.banyakGaris[2] = p.banyakGaris[3] = 2 * n - 1;
  for (int t = 0; t < 4; ++t)
    for (int g = 0; g < p.banyakGaris[t]; ++g) p.bebas[t][g] = p.adaRatu[t][g] = 0;
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      if (grid[r][c] != 'W') {
        for (int t = 0; t < 4; ++t) p.bebas[t][p.garis(t, r, c)] |= (unsigned short)(1u << p.posisi(t, r, c));
        p.status[r * 12 + c] = 0;
      }
  for (int t = 0; t < 4; ++t) {
    p.segHidup[t] = 0;
    for (int g = 0; g < p.banyakGaris[t]; ++g) {
      unsigned f = p.bebas[t][g];
      p.hidup[t][g] = (unsigned short)f;
      p.segHidup[t] += __builtin_popcount(f & ~(f << 1));  // banyak bit awal segmen
    }
  }
  p.puncak = 0;
  p.gagal = false;
  p.hasil = nullptr;
  p.terbaik = 0;
  p.cari<1>(0);  // fase 1: M = p.terbaik
  p.jumlahPapan = 0;
  p.cari<2>(0);  // fase 2: hitung papan
  hasil.reserve((size_t)p.jumlahPapan);
  p.hasil = &hasil;
  p.cari<2>(0);  // fase 3: simpan papan
  return hasil;
}
