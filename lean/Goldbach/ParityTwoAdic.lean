import Goldbach.ParityAux

/-!
# Parity (b), (b′), (b″), (c): the 2-adic consequences

Conditional on `JacobiOdd` and `RhoFormula` (both proved elsewhere, assembled in `Goldbach.Parity`):
* `rho_odd_primePowSq`: for `n ≡ 3 (mod 8)`, `ρ(n)` odd implies `PrimePowSq n`;
* `W_eq`: for `n ≡ 3 (mod 8)` with `ρ(n) > 0`, `W(n) = v₂(ρ(n)) + 1`;
* `parity_two_shapes_of_inputs`, `parity_two_p_of_inputs`, `parity_two_pq_of_inputs`,
  `parity_tower_of_inputs`: the statements (b), (b′), (b″), (c) from the two inputs.
-/

namespace Goldbach.Parity

open Finset

/-! ### 2-adic helpers -/

lemma padicValNat_two_of_mod {n k : ℕ} (h : n % 2 ^ (k + 1) = 2 ^ k) : padicValNat 2 n = k := by
  have hn : n = 2 ^ k * (2 * (n / 2 ^ (k + 1)) + 1) := by
    have h1 := Nat.div_add_mod n (2 ^ (k + 1))
    rw [h] at h1
    generalize n / 2 ^ (k + 1) = q at h1 ⊢
    rw [← h1, pow_succ]
    ring
  have hne : 2 * (n / 2 ^ (k + 1)) + 1 ≠ 0 := by omega
  rw [hn, padicValNat.mul (by positivity) hne, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

lemma padicValNat_prod_eq {ι : Type*} (S : Finset ι) (g : ι → ℕ) (hg : ∀ x ∈ S, g x ≠ 0) :
    padicValNat 2 (∏ x ∈ S, g x) = ∑ x ∈ S, padicValNat 2 (g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha,
      padicValNat.mul (hg a (mem_insert_self a S))
        (prod_ne_zero_iff.2 (fun x hx => hg x (mem_insert_of_mem hx))),
      ih (fun x hx => hg x (mem_insert_of_mem hx))]

lemma exists_unique_one_of_sum_eq_one {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h : ∑ x ∈ S, f x = 1) : ∃ a ∈ S, f a = 1 ∧ ∀ b ∈ S, b ≠ a → f b = 0 := by
  classical
  obtain ⟨a, ha, hfa⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ x ∈ S, f x ≠ 0)
  have hle : f a ≤ ∑ x ∈ S, f x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
  have h1 : f a = 1 := by omega
  refine ⟨a, ha, h1, fun b hb hba => ?_⟩
  have hs := Finset.add_sum_erase S f ha
  have h0 : ∑ x ∈ S.erase a, f x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.1 h0) b (Finset.mem_erase.2 ⟨hba, hb⟩)

lemma isSquare_of_even_factorization {m : ℕ} (hm : m ≠ 0) (h : ∀ r, Even (m.factorization r)) :
    ∃ k, m = k ^ 2 := by
  refine ⟨∏ r ∈ m.primeFactors, r ^ (m.factorization r / 2), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod]
  refine Finset.prod_congr (by simp [Nat.support_factorization]) (fun r _ => ?_)
  rw [← pow_mul]
  congr 1
  obtain ⟨t, ht⟩ := h r
  omega

/-! ### From the divisor formula to `W` and `PrimePowSq` -/

lemma rhoFactor_ne_zero_of_rho {n : ℕ} (hR : RhoFormula) (hn : n % 8 = 3) (h0 : rho n ≠ 0) :
    ∀ q ∈ n.primeFactors, rhoFactor q (n.factorization q) ≠ 0 := by
  intro q hq
  have hP := hR n hn
  have : ∏ q ∈ n.primeFactors, rhoFactor q (n.factorization q) ≠ 0 := by rw [← hP]; omega
  exact (Finset.prod_ne_zero_iff.1 this) q hq

theorem W_eq (hR : RhoFormula) {n : ℕ} (hn : n % 8 = 3) (h0 : rho n ≠ 0) :
    W n = padicValNat 2 (rho n) + 1 := by
  have hP := hR n hn
  have hne := rhoFactor_ne_zero_of_rho hR hn h0
  have hv : padicValNat 2 (2 * rho n) = padicValNat 2 (rho n) + 1 := by
    rw [padicValNat.mul (by norm_num) h0, padicValNat.self (by norm_num)]; ring
  rw [hP, padicValNat_prod_eq _ _ hne] at hv
  rw [← sum_filter_add_sum_filter_not n.primeFactors (fun q => q % 8 = 1 ∨ q % 8 = 3)] at hv
  have h2 : ∑ q ∈ n.primeFactors.filter (fun q => ¬ (q % 8 = 1 ∨ q % 8 = 3)),
      padicValNat 2 (rhoFactor q (n.factorization q)) = 0 := by
    apply sum_eq_zero
    intro q hq
    rw [mem_filter] at hq
    have := rhoFactor_nonsplit_even hq.2 (hne q hq.1)
    rw [rhoFactor_nonsplit hq.2, if_pos this]
    simp
  have h1 : ∑ q ∈ n.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3),
      padicValNat 2 (rhoFactor q (n.factorization q)) = W n := by
    unfold W
    apply sum_congr rfl
    intro q hq
    rw [mem_filter] at hq
    rw [rhoFactor_split hq.2]
  rw [h1, h2] at hv
  omega

theorem rho_odd_primePowSq (hR : RhoFormula) {n : ℕ} (hn : n % 8 = 3) (hodd : rho n % 2 = 1) :
    PrimePowSq n := by
  have h0 : rho n ≠ 0 := by omega
  have hne := rhoFactor_ne_zero_of_rho hR hn h0
  have hW := W_eq hR hn h0
  have hv0 : padicValNat 2 (rho n) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  have hW1 : W n = 1 := by omega
  obtain ⟨q₀, hq₀, hf1, hfo⟩ := exists_unique_one_of_sum_eq_one _ _ (hW1 : ∑ q ∈ n.primeFactors.filter
    (fun q => q % 8 = 1 ∨ q % 8 = 3), padicValNat 2 (n.factorization q + 1) = 1)
  rw [mem_filter] at hq₀
  obtain ⟨hq₀pf, hq₀split⟩ := hq₀
  have hq₀p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀pf
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  set e₀ := n.factorization q₀ with he₀
  have he1 : e₀ % 4 = 1 := by
    have hd2 : 2 ^ 1 ∣ e₀ + 1 := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
    have hd4 : ¬ 2 ^ 2 ∣ e₀ + 1 := fun hd => by
      have := (padicValNat_dvd_iff_le (by omega)).1 hd
      omega
    omega
  -- all other exponents are even
  have heven : ∀ r : ℕ, r ≠ q₀ → Even (n.factorization r) := by
    intro r hr
    by_cases hrp : r ∈ n.primeFactors
    · by_cases hs : r % 8 = 1 ∨ r % 8 = 3
      · have := hfo r (mem_filter.2 ⟨hrp, hs⟩) hr
        have hnd : ¬ 2 ∣ n.factorization r + 1 := fun hd => by
          have := (padicValNat_dvd_iff_le (by omega)).1 (by simpa using hd : 2 ^ 1 ∣ n.factorization r + 1)
          omega
        rw [Nat.even_iff]; omega
      · rw [Nat.even_iff]; exact rhoFactor_nonsplit_even hs (hne r hrp)
    · have : n.factorization r = 0 := by
        by_contra hne0
        exact hrp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne0)
      rw [this]; exact Even.zero
  have hnn : q₀ ^ e₀ * (n / q₀ ^ e₀) = n := Nat.ordProj_mul_ordCompl_eq_self n q₀
  have hn'0 : n / q₀ ^ e₀ ≠ 0 := by
    intro h; rw [h, mul_zero] at hnn; exact hn0 hnn.symm
  have hn'ev : ∀ r, Even ((n / q₀ ^ e₀).factorization r) := by
    intro r
    rw [Nat.factorization_ordCompl]
    by_cases hr : r = q₀
    · subst hr; simp
    · rw [Finsupp.erase_ne hr]; exact heven r hr
  obtain ⟨m, hm⟩ := isSquare_of_even_factorization hn'0 hn'ev
  have hq₀m : ¬ q₀ ∣ m := by
    intro hd
    apply Nat.not_dvd_ordCompl hq₀p hn0
    rw [hm]
    exact Dvd.dvd.pow hd (by norm_num)
  refine ⟨q₀, e₀ / 4, m, hq₀p, hq₀split, (Nat.Prime.coprime_iff_not_dvd hq₀p).2 hq₀m, ?_⟩
  have h4 : 4 * (e₀ / 4) + 1 = e₀ := by omega
  rw [h4, ← hm]
  exact hnn.symm

/-! ### The headline statements, conditional on the two inputs -/

/-- `v₂(8A) = 3 + v₂(A)` when `A ≠ 0`. -/
lemma padicValNat_eight_mul {A : ℕ} (hA : A ≠ 0) : padicValNat 2 (8 * A) = 3 + padicValNat 2 A := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, padicValNat.mul (by positivity) hA, padicValNat.prime_pow]

theorem parity_two_shapes_of_inputs (hJ : JacobiOdd) (hR : RhoFormula) : parity_two_shapes := by
  intro N hN hv
  have hA := parity_pair_count_of_jacobi hJ N hN
  have hA0 : pairCount N ≠ 0 := by
    intro h
    rw [h, mul_zero] at hA
    rw [← hA] at hv
    simp at hv
  have hv8 := padicValNat_eight_mul hA0
  rw [hA] at hv8
  have hAodd : pairCount N % 2 = 1 := by
    by_contra hc
    have h2 : 2 ^ 1 ∣ pairCount N := by simpa using (by omega : 2 ∣ pairCount N)
    have := (padicValNat_dvd_iff_le hA0).1 h2
    omega
  have hex : ∃ a ∈ (range N).filter (fun a => a % 16 = 3), (rho a * rho (N - a)) % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    have : 2 ∣ pairCount N := Finset.dvd_sum (fun a ha => by have := hcon a ha; omega)
    omega
  obtain ⟨a, ha, hodd⟩ := hex
  rw [mem_filter, mem_range] at ha
  have hmul := Nat.odd_mul.1 (Nat.odd_iff.2 hodd)
  have hr1 : rho a % 2 = 1 := Nat.odd_iff.1 hmul.1
  have hr2 : rho (N - a) % 2 = 1 := Nat.odd_iff.1 hmul.2
  exact ⟨a, N - a, by omega, ha.2, by omega, rho_odd_primePowSq hR (by omega) hr1,
    rho_odd_primePowSq hR (by omega) hr2⟩

theorem parity_two_p_of_inputs (hJ : JacobiOdd) (hR : RhoFormula) : parity_two_p := by
  intro p hp hp16
  refine parity_two_shapes_of_inputs hJ hR (2 * p) (by omega) ?_
  have h2 : 2 * p / 2 = p := by omega
  rw [h2, sigma_one_prime hp]
  exact padicValNat_two_of_mod (k := 3) (by norm_num [pow_succ]; omega)

theorem parity_two_pq_of_inputs (hJ : JacobiOdd) (hR : RhoFormula) : parity_two_pq := by
  intro p q hp hq hp8 hq8
  have hne : p ≠ q := by rintro rfl; omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have hpq : (p * q) % 8 = 7 := by rw [Nat.mul_mod, hp8, hq8]
  have hN : (2 * p * q) % 16 = 14 := by
    have : 2 * p * q = 2 * (p * q) := by ring
    omega
  refine parity_two_shapes_of_inputs hJ hR (2 * p * q) hN ?_
  have h2 : 2 * p * q / 2 = p * q := by
    rw [mul_assoc]; exact Nat.mul_div_cancel_left (p * q) (by norm_num)
  rw [h2, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_prime hp,
    sigma_one_prime hq, padicValNat.mul (by omega) (by omega)]
  have v1 : padicValNat 2 (p + 1) = 1 := padicValNat_two_of_mod (k := 1) (by norm_num [pow_succ]; omega)
  have v2 : padicValNat 2 (q + 1) = 2 := padicValNat_two_of_mod (k := 2) (by norm_num [pow_succ]; omega)
  rw [v1, v2]

theorem parity_tower_of_inputs (hJ : JacobiOdd) (hR : RhoFormula) : parity_tower := by
  intro N hN
  have hA := parity_pair_count_of_jacobi hJ N hN
  have hσ : 0 < ArithmeticFunction.sigma 1 (N / 2) :=
    ArithmeticFunction.sigma_pos 1 (N / 2) (by omega)
  have hA0 : pairCount N ≠ 0 := by
    intro h; rw [h, mul_zero] at hA; omega
  have hv8 := padicValNat_eight_mul hA0
  rw [hA] at hv8
  -- the nonzero terms
  have hex : ∃ a ∈ (range N).filter (fun a => a % 16 = 3), rho a * rho (N - a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hA0
    exact Finset.sum_eq_zero hcon
  obtain ⟨a₁, ha₁, hne₁⟩ := hex
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image
    (((range N).filter (fun a => a % 16 = 3)).filter (fun a => rho a * rho (N - a) ≠ 0))
    (fun a => padicValNat 2 (rho a * rho (N - a))) ⟨a₁, mem_filter.2 ⟨ha₁, hne₁⟩⟩
  rw [mem_filter] at ha₀
  obtain ⟨ha₀T, ha₀ne⟩ := ha₀
  rw [mem_filter, mem_range] at ha₀T
  have hdvd : 2 ^ padicValNat 2 (rho a₀ * rho (N - a₀)) ∣ pairCount N := by
    apply Finset.dvd_sum
    intro a ha
    by_cases hz : rho a * rho (N - a) = 0
    · rw [hz]; exact dvd_zero _
    · exact (padicValNat_dvd_iff_le hz).2 (hmin a (mem_filter.2 ⟨ha, hz⟩))
  have hk := (padicValNat_dvd_iff_le hA0).1 hdvd
  have hρ1 : rho a₀ ≠ 0 := fun h => ha₀ne (by rw [h, zero_mul])
  have hρ2 : rho (N - a₀) ≠ 0 := fun h => ha₀ne (by rw [h, mul_zero])
  have hW1 := W_eq hR (n := a₀) (by omega) hρ1
  have hW2 := W_eq hR (n := N - a₀) (by omega) hρ2
  have hmul := padicValNat.mul (p := 2) hρ1 hρ2
  refine ⟨a₀, ha₀T.1, ha₀T.2, Nat.pos_of_ne_zero hρ1, Nat.pos_of_ne_zero hρ2, ?_⟩
  omega

end Goldbach.Parity
