import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Target

private theorem reverse_positive {n : ℕ} (hn : 0 < n) : 0 < larisReverse n := by
  apply Nat.pos_of_ne_zero
  intro h
  apply Nat.getLast_digit_ne_zero 10 hn.ne'
  apply Nat.digits_zero_of_eq_zero (by decide : (10 : ℕ) ≠ 0) h
  exact List.mem_reverse.mpr (List.getLast_mem _)

def repunit (length : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.replicate length 1)

private theorem repeat_digit (length digit : ℕ) :
    Nat.ofDigits 10 (List.replicate length digit) = digit * repunit length := by
  induction length with
  | zero => simp [repunit]
  | succ length ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, repunit] at ih ⊢
    rw [ih]
    ring

def repunitFactors : ℕ → List ℕ
  | 1 => []
  | 2 => [11]
  | 3 => [3, 37]
  | 4 => [11, 101]
  | 5 => [41, 271]
  | 6 => [3, 7, 11, 13, 37]
  | 7 => [239, 4649]
  | 8 => [11, 73, 101, 137]
  | 9 => [3, 3, 37, 333667]
  | 10 => [11, 41, 271, 9091]
  | 11 => [21649, 513239]
  | 12 => [3, 7, 11, 13, 37, 101, 9901]
  | _ => []

theorem repunit_factor_products (i : Fin 12) :
    (repunitFactors (i.val + 1)).prod = repunit (i.val + 1) := by
  fin_cases i <;> decide +kernel

theorem repunit_factor_primes (i : Fin 12) :
    ∀ p ∈ repunitFactors (i.val + 1), p.Prime := by
  fin_cases i <;> norm_num [repunitFactors]

def factorCandidates : List ℕ → List ℕ
  | [] => List.range' 1 9
  | p :: ps =>
      let rest := factorCandidates ps
      rest ++ rest.map (p * ·)

theorem factorCandidates_complete (ps : List ℕ) {d n : ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hd : 0 < d) (hd' : d ≤ 9)
    (hn : 0 < n) (hdiv : n ∣ d * ps.prod) :
    n ∈ factorCandidates ps := by
  induction ps generalizing n with
  | nil =>
    simp only [List.prod_nil, Nat.mul_one] at hdiv
    rw [factorCandidates, List.mem_range'_1]
    have h := Nat.le_of_dvd hd hdiv
    omega
  | cons p ps ih =>
    have hp := hprime p (by simp)
    have hps (q : ℕ) (hq : q ∈ ps) := hprime q (List.mem_cons_of_mem p hq)
    have h : n ∣ p * (d * ps.prod) := by simpa [Nat.mul_left_comm d p] using hdiv
    rw [factorCandidates, List.mem_append]
    by_cases hpn : p ∣ n
    · obtain ⟨a, rfl⟩ := hpn
      have ha : 0 < a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hn
      have had := Nat.dvd_of_mul_dvd_mul_left hp.pos h
      exact Or.inr (List.mem_map.mpr ⟨a, ih hps ha had, rfl⟩)
    · have hcop := (hp.coprime_iff_not_dvd.mpr hpn).symm
      exact Or.inl (ih hps hn (hcop.dvd_of_dvd_mul_left h))

def checkFactorCandidate (n : ℕ) : Bool :=
  if n < 1000000 then decide (larisCount n = 1 → n = 1 ∨ n = 2 ∨ n = 3) else true

theorem check_repunit_candidates (i : Fin 12) :
    (factorCandidates (repunitFactors (i.val + 1))).all checkFactorCandidate = true := by
  fin_cases i <;> decide +kernel

theorem reversal_repdigit_finite (n : ℕ) (hn : 0 < n) (hn' : n < 1000000) :
    larisCount n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 3 := by
  constructor
  · intro hcount
    let digits := Nat.digits 10 (larisProduct n)
    have hnonzero : 0 < larisProduct n := Nat.mul_pos hn (reverse_positive hn)
    have hlength : 0 < digits.length :=
      List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hnonzero.ne')
    have hnd : (Nat.digits 10 n).length ≤ 6 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn'
    have hrev : larisReverse n < 1000000 := by
      have hsize := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
        (l := (Nat.digits 10 n).reverse) (fun l hl =>
          Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hl))
      rw [List.length_reverse] at hsize
      exact hsize.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) hnd)
    have hpbound : larisProduct n < 10 ^ 12 := by
      have h := (Nat.mul_lt_mul_of_pos_right hn' (reverse_positive hn)).trans_le
        (Nat.mul_le_mul_left 1000000 hrev.le)
      exact h
    have hnlen : digits.length ≤ 12 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) (larisProduct n)).mpr hpbound
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcount
    have hdm : d ∈ digits := by rw [← List.mem_toFinset, hd]; simp
    have hd' : d ≤ 9 := by
      have h := Nat.digits_lt_base (by decide : 1 < 10) hdm
      omega
    have hrep : digits = List.replicate digits.length d := by
      refine List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
      intro x hx
      have hx' := List.mem_toFinset.mpr hx
      rwa [hd, Finset.mem_singleton] at hx'
    have hp : larisProduct n = d * repunit digits.length := by
      rw [← repeat_digit, ← hrep]
      exact (Nat.ofDigits_digits 10 (larisProduct n)).symm
    have hdpos : 0 < d := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hp
      omega
    let i : Fin 12 := ⟨digits.length - 1, by omega⟩
    have hi : i.val + 1 = digits.length := by dsimp [i]; omega
    have hdiv : n ∣ d * (repunitFactors (i.val + 1)).prod := by
      rw [repunit_factor_products, hi, ← hp]
      exact dvd_mul_right n (larisReverse n)
    have hm := factorCandidates_complete _ (repunit_factor_primes i) hdpos hd' hn hdiv
    have hc := List.all_eq_true.mp (check_repunit_candidates i) n hm
    simpa [checkFactorCandidate, hn', hcount] using hc
  · rintro (rfl | rfl | rfl) <;> decide
