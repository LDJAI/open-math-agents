import Residual

namespace LDJAI
open OMA.S_oeis_a352920 OMA.S_oeis_a352923 OMA.R_oeis_a352923_R1
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option linter.style.longLine false
def cert : List ℕ := [
  1, 2, 4, 3, 8, 5, 10, 16, 6, 9, 18, 12, 17, 14, 32, 7, 24, 33,
  20, 11, 36, 19, 40, 21, 34, 13, 48, 15, 64, 22, 41, 66, 25, 38, 65, 26,
  37, 72, 23, 96, 27, 68, 35, 28, 67, 44, 80, 39, 88, 128, 29, 98, 129, 30,
  97, 130, 45, 82, 132, 42, 69, 50, 73, 52, 74, 49, 70, 56, 71, 136, 51, 76,
  131, 60, 192, 31, 160, 75, 144, 43, 84, 137, 54, 193, 46, 81, 134, 57, 194, 53,
  138, 85, 162, 77, 146, 100, 139, 112, 133, 58, 196, 59, 256, 47, 208, 257, 62, 320,
  55, 200, 258, 61, 322, 140, 83, 164, 89, 166, 264, 86, 161, 78, 145, 102, 152, 99,
  148, 104, 135, 120, 259, 92, 163, 260, 90, 165, 266, 101, 154, 261, 106, 149, 288, 79,
  176, 262, 105, 150, 265, 114, 141, 272, 103, 280, 167, 328, 147, 108, 273, 110, 384, 63,
  448]

theorem cert_eq (j : ℕ) (hj : j < cert.length) :
    build j = cert.take (j+1) :=
  build_eq_take_of_valid cert (by decide) (by decide) (by decide +kernel) j hj

theorem at_5 (n : ℕ) (h : b n = 2^5 - 1) :
    b (n-1) = 192 ∧ b (n+1) = 160 := by
  have hit (j : ℕ) (hj : j < cert.length) :
      c (j+1) = (cert.take (j+1)).getLastD 0 := by
    simpa [c] using congrArg (fun l : List ℕ => l.getLastD 0) (cert_eq j hj)
  rw [index_eq] at h
  have val : c 76 = 2^5 - 1 := by
    rw [hit 75 (by decide)]
    decide
  have hn := inj (h.trans val.symm)
  subst n
  rw [index_eq, index_eq, hit 74 (by decide), hit 76 (by decide)]
  decide

#print axioms at_5
theorem at_6 (n : ℕ) (h : b n = 2^6 - 1) :
    b (n-1) = 384 ∧ b (n+1) = 448 := by
  have hit (j : ℕ) (hj : j < cert.length) :
      c (j+1) = (cert.take (j+1)).getLastD 0 := by
    simpa [c] using congrArg (fun l : List ℕ => l.getLastD 0) (cert_eq j hj)
  rw [index_eq] at h
  have val : c 162 = 2^6 - 1 := by
    rw [hit 161 (by decide)]
    decide
  have hn := inj (h.trans val.symm)
  subst n
  rw [index_eq, index_eq, hit 160 (by decide), hit 162 (by decide)]
  decide

#print axioms at_6
end LDJAI
