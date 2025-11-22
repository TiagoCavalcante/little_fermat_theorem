import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

open Nat

def S p := Finset.Icc 1 (p - 1)

lemma mem_S {p k} :
    k ∈ S p ↔ 1 ≤ k ∧ k ≤ p - 1 := by simp [S]

lemma one_le_of_mem_S {p k} (hk : k ∈ S p) :
    1 ≤ k := (mem_S.1 hk).1

lemma lt_p_of_mem_S {p k} (hp : p.Prime) (hk : k ∈ S p) : k < p := by
  rcases mem_S.1 hk with ⟨_, hk2⟩
  have := Nat.lt_succ_of_le hk2
  simpa [Nat.sub_add_cancel hp.pos]

lemma not_dvd_of_mem_S {p k} (hp : p.Prime) (hk : k ∈ S p) : ¬ p ∣ k := by
  have hk0 : 0 < k := (mem_S.1 hk).1
  have hk_ne_zero := Nat.ne_of_gt hk0
  have hk_lt : k < p := lt_p_of_mem_S hp hk
  have hcop_pk : p.Coprime k := Nat.coprime_of_lt_prime hk_ne_zero hk_lt hp
  exact hp.coprime_iff_not_dvd.1 hcop_pk

lemma mul_mod_injOn
    {p a} (hp : p.Prime) (ha : a.Coprime p) :
    Set.InjOn (fun k ↦ a * k % p) (S p) := by
  intro i hi j hj hEq

  have hcop : p.gcd a = 1 := ha.symm.gcd_eq_one

  have hij : i ≡ j [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcop hEq

  have hp' : p - 1 < p :=
    Nat.pred_lt_of_lt hp.pos

  have hi_lt : i < p :=
    Nat.lt_of_le_of_lt (mem_S.1 hi).2 hp'
  have hj_lt : j < p :=
    Nat.lt_of_le_of_lt (mem_S.1 hj).2 hp'

  exact hij.eq_of_lt_of_lt hi_lt hj_lt

lemma image_mul_mod_eq_S
    {p a} (hp : p.Prime) (ha : a.Coprime p) :
    (S p).image (fun k ↦ a * k % p) = S p := by
  have hsubset :
      (S p).image (fun k ↦ a * k % p) ⊆ S p := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨k, hkS, rfl⟩

    have hlt : a * k % p < p := Nat.mod_lt _ hp.pos

    have hk_nonzero : a * k % p ≠ 0 := by
      intro hzero
      have hdiv := Nat.modEq_zero_iff_dvd.1 hzero

      have hpa : ¬ p ∣ a := hp.coprime_iff_not_dvd.1 ha.symm
      have hpk : ¬ p ∣ k := not_dvd_of_mem_S hp hkS

      cases hp.dvd_mul.1 hdiv with
      | inl h => exact hpa h
      | inr h => exact hpk h

    have hpos := Nat.pos_of_ne_zero hk_nonzero
    have hle_pred := Nat.le_pred_of_lt hlt

    exact mem_S.2 ⟨hpos, hle_pred⟩

  have hinj := mul_mod_injOn hp ha
  have hcard := Finset.card_image_iff.2 hinj

  simpa [hcard] using Finset.eq_of_subset_of_card_le hsubset

lemma prod_image_mul_mod_eq_prod_S
    {p a} (hp : p.Prime) (ha : a.Coprime p) :
    ∏ k ∈ S p, a * k % p = ∏ k ∈ S p, k := by
  have himg := image_mul_mod_eq_S hp ha
  have hinj := mul_mod_injOn hp ha

  have hprod_image :
      ∏ k ∈ (S p).image (fun k ↦ a * k % p), k
        = ∏ k ∈ S p, a * k % p :=
    Finset.prod_image hinj

  calc
    ∏ k ∈ S p, a * k % p
      = ∏ k ∈ (S p).image (fun k ↦ a * k % p), k := hprod_image.symm
    _ = ∏ k ∈ S p, k := by simp [himg]

lemma prod_mul_mod_congr
    {p a} (hp : p.Prime) :
    ∏ k ∈ S p, a * k % p ≡ ∏ k ∈ S p, a * k [MOD p] := by
  have h_factor : ∀ k, a * k % p ≡ a * k [MOD p] := by
    intro k
    unfold Nat.ModEq
    have hlt : a * k % p < p := Nat.mod_lt _ hp.pos
    simp

  refine Finset.induction_on (S p) ?h_nil ?h_insert
  · simp [Nat.ModEq]
  · intro k s hk ih
    have := Nat.ModEq.mul (h_factor k) ih
    simpa [hk]

lemma prod_mul_congr_prod_S
    {p a} (hp : p.Prime) (ha : a.Coprime p) :
    ∏ k ∈ S p, a * k ≡ ∏ k ∈ S p, k [MOD p] := by
  have h1 := prod_mul_mod_congr (a := a) hp

  have h2 :
      ∏ k ∈ S p, a * k % p ≡ ∏ k ∈ S p, k [MOD p] := by
    have h := prod_image_mul_mod_eq_prod_S hp ha
    simp [Nat.ModEq, h]

  exact h1.symm.trans h2

lemma prod_mul_eq_pow_factorial
    {p a} :
    ∏ k ∈ S p, a * k = (∏ k ∈ S p, k) * a ^ (p - 1) := by
  calc
    ∏ k ∈ S p, a * k
      = (∏ k ∈ S p, a) * (∏ k ∈ S p, k) :=
        Finset.prod_mul_distrib
    _ = (∏ k ∈ S p, k) * a ^ (p - 1) := by
        simp [S, mul_comm]

lemma prod_S_eq_factorial p :
    ∏ k ∈ S p, k = (p - 1)! :=
  Finset.prod_Ico_id_eq_factorial (p - 1)

lemma fermat_little_coprime
    {p a} (hp : p.Prime) (ha : a.Coprime p) :
    a ^ (p - 1) ≡ 1 [MOD p] := by
  have hprod
      : (p - 1)! * a ^ (p - 1) ≡ (p - 1)! * 1 [MOD p] := by
    have h  := prod_mul_congr_prod_S hp ha
    have h' := prod_mul_eq_pow_factorial (p := p) (a := a)
    simpa [h', prod_S_eq_factorial] using h

  have hpred : p - 1 < p :=
    Nat.pred_lt_of_lt hp.pos

  have hcop : Nat.gcd p (p - 1)! = 1 :=
    Nat.Prime.coprime_factorial_of_lt hp hpred

  exact Nat.ModEq.cancel_left_of_coprime hcop hprod

theorem fermat_little
    {p a} (hp : p.Prime) :
    a ^ p ≡ a [MOD p] := by
  by_cases hdiv : p ∣ a
  · have h0 : a ≡ 0 [MOD p] := Dvd.dvd.modEq_zero_nat hdiv
    have hz : 0 ^ p = 0 := Nat.zero_pow hp.pos
    have h0' : a ^ p ≡ 0 [MOD p] := by
      simpa [hz] using h0.pow p
    exact h0'.trans h0.symm

  · have hcop_pa : p.Coprime a :=
      hp.coprime_iff_not_dvd.2 hdiv
    have hφ : a ^ (p - 1) ≡ 1 [MOD p] :=
      fermat_little_coprime hp hcop_pa.symm
    have hmul : a ^ (p - 1 + 1) ≡ a [MOD p] := by
      simpa using hφ.mul_right a
    have hsucc : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    simpa [hsucc] using hmul
