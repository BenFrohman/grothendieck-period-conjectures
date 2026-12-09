/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# Lindemann's theorem: π is transcendental over ℚ

A complete proof, with no hypotheses, of `Transcendental ℚ Real.pi`.

The proof is Lindemann's (1882), in the form of Hermite–Lindemann with the analytic estimate
`LindemannWeierstrass.exp_polynomial_approx` that Mathlib already provides.

1. **Algebraic part** (`exists_int_poly`). If `α` is algebraic over `ℚ` and `1 + e^α = 0`, let
   `α₁, …, α_d` be the conjugates of `α` in the splitting field `L` of its minimal polynomial, and
   embed `L` in `ℂ`. Expanding `∏ⱼ (1 + e^{αⱼ}) = 0` gives `∑_{T ⊆ {α₁,…,α_d}} e^{∑ T} = 0`.
   The polynomial `∏_{T, ∑T ≠ 0} (X - ∑T)` is fixed by every element of `Gal(L/ℚ)`, which only
   permutes the subsets `T`, so its coefficients are rational (Galois correspondence). Clearing
   denominators gives `f ∈ ℤ[X]` with `f(0) ≠ 0` whose complex roots are exactly the nonzero subset
   sums, and `∑_{r ∈ roots f} e^r + k = 0`, where `k ≥ 1` counts the subsets with sum `0`
   (the empty one among them).
2. **Analytic part** (`false_of_exp_sum`). For large primes `p`, the estimate gives integers
   `nₚ` with `p ∤ nₚ` and integer polynomials `gₚ` with `|nₚ e^r - p gₚ(r)| ≤ c^p/(p-1)!` at every
   root `r` of `f`. Summing over the roots, `a^{p·deg f} (nₚ k + p ∑ gₚ(r))` is a nonzero integer
   (`p` divides the second term but not the first) of absolute value below `1` for large `p`.
3. **π** (`transcendental_pi`). If `π` were algebraic, so would be `α = π i`, and
   `1 + e^{π i} = 0`.
-/

noncomputable section

open Polynomial

open scoped Nat

namespace GrothendieckPeriod
namespace PiTranscendence

/-- **Analytic part.** No integer polynomial `f` with `f(0) ≠ 0` can satisfy
`∑_{r ∈ roots f} e^r + k = 0` with `k` a positive integer. -/
theorem false_of_exp_sum (f : ℤ[X]) (hf0 : f.eval 0 ≠ 0) (k : ℕ) (hk : 0 < k)
    (hsum : ((f.aroots ℂ).map Complex.exp).sum + (k : ℂ) = 0) : False := by
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hf0
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  -- the constant `m * B` and the eventual bound `m * B * (B ^ n / n!) < 1`
  have hlim : Filter.Tendsto
      (fun n : ℕ => ((Multiset.card (f.aroots ℂ) : ℝ) * (|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|))
        * ((|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|) ^ n / (n ! : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop
      (|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|)).const_mul
      ((Multiset.card (f.aroots ℂ) : ℝ) * (|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  obtain ⟨p, hp_ge, pp⟩ := Nat.exists_infinite_primes
    (n0 + (f.eval 0).natAbs + f.leadingCoeff.natAbs + k + 2)
  have hp_gt : p > (f.eval 0).natAbs := by omega
  obtain ⟨n, hn_ndvd, g, hg_deg, hbound⟩ := hc p hp_gt pp
  -- integrality: `a ^ (p * deg f) * ∑ g(r)` is an integer
  obtain ⟨M, hM⟩ := Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap (A := ℂ)
    f g f.leadingCoeff (p * f.natDegree) dvd_rfl (hg_deg.trans (Nat.sub_le _ _))
    (IsAlgClosed.splits _)
  have hM' : (M : ℂ) = (f.leadingCoeff : ℂ) ^ (p * f.natDegree) *
      ((f.aroots ℂ).map (fun x => aeval x g)).sum := by
    have h := hM
    simp only [algebraMap_int_eq, eq_intCast] at h
    rw [h, zsmul_eq_mul]
    push_cast
    rfl
  -- the sum of the approximation errors
  set S : ℂ := ((f.aroots ℂ).map (fun r => n • Complex.exp r - p • aeval r g)).sum with hS_def
  have hS : S = (n : ℂ) * ((f.aroots ℂ).map Complex.exp).sum -
      (p : ℂ) * ((f.aroots ℂ).map (fun x => aeval x g)).sum := by
    rw [hS_def]
    simp only [zsmul_eq_mul, nsmul_eq_mul, Multiset.sum_map_sub, Multiset.sum_map_mul_left]
  have hE : ((f.aroots ℂ).map Complex.exp).sum = -(k : ℂ) := eq_neg_of_add_eq_zero_left hsum
  set z : ℤ := f.leadingCoeff ^ (p * f.natDegree) * n * k + p * M with hz_def
  have hz : (z : ℂ) = -((f.leadingCoeff : ℂ) ^ (p * f.natDegree)) * S := by
    rw [hS, hE, hz_def]
    push_cast
    rw [hM']
    ring
  -- `‖S‖ ≤ m * c ^ p / (p - 1)!`
  have hSle : ‖S‖ ≤ (Multiset.card (f.aroots ℂ) : ℝ) * (c ^ p / ((p - 1)! : ℝ)) := by
    rw [hS_def]
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ (c ^ p / ((p - 1)! : ℝ)) ?_).trans ?_
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact hbound hr
    · rw [Multiset.card_map, nsmul_eq_mul]
  have hcp : c ^ p ≤ |c| ^ p := (le_abs_self _).trans (abs_pow c p).le
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel pp.one_le
  have hBpow : (|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|) *
      (|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|) ^ (p - 1) =
      |(f.leadingCoeff : ℝ)| ^ (p * f.natDegree) * |c| ^ p := by
    rw [← pow_succ', hp1, mul_pow, ← pow_mul, mul_comm f.natDegree p]
  have hzlt : |(z : ℝ)| < 1 := by
    have hnorm : ‖(z : ℂ)‖ = |(f.leadingCoeff : ℝ)| ^ (p * f.natDegree) * ‖S‖ := by
      rw [hz, norm_mul, norm_neg, norm_pow, Complex.norm_intCast]
    rw [← Complex.norm_intCast, hnorm]
    calc |(f.leadingCoeff : ℝ)| ^ (p * f.natDegree) * ‖S‖
        ≤ |(f.leadingCoeff : ℝ)| ^ (p * f.natDegree) *
            ((Multiset.card (f.aroots ℂ) : ℝ) * (c ^ p / ((p - 1)! : ℝ))) := by
          gcongr
      _ ≤ |(f.leadingCoeff : ℝ)| ^ (p * f.natDegree) *
            ((Multiset.card (f.aroots ℂ) : ℝ) * (|c| ^ p / ((p - 1)! : ℝ))) := by
          gcongr
      _ = ((Multiset.card (f.aroots ℂ) : ℝ) * (|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|))
            * ((|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|) ^ (p - 1) / ((p - 1)! : ℝ)) := by
          rw [show ((Multiset.card (f.aroots ℂ) : ℝ) *
              (|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|)) *
              ((|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|) ^ (p - 1) / ((p - 1)! : ℝ)) =
              (Multiset.card (f.aroots ℂ) : ℝ) *
              ((|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|) *
              (|(f.leadingCoeff : ℝ)| ^ f.natDegree * |c|) ^ (p - 1)) / ((p - 1)! : ℝ) by ring,
            hBpow]
          ring
      _ < 1 := hn0 (p - 1) (by omega)
  have hz0 : z = 0 := by
    have h1 : |z| < 1 := by exact_mod_cast hzlt
    rw [abs_lt] at h1
    omega
  -- `p` divides `a ^ (p * deg f) * n * k`, which is impossible
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp pp
  have hdvd : (p : ℤ) ∣ f.leadingCoeff ^ (p * f.natDegree) * n * k :=
    ⟨-M, by linear_combination hz0⟩
  rcases hp.dvd_or_dvd hdvd with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · have h' : (p : ℤ) ∣ f.leadingCoeff := hp.dvd_of_dvd_pow h
      have h'' : p ∣ f.leadingCoeff.natAbs := Int.natCast_dvd.mp h'
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h''
      omega
    · exact hn_ndvd h
  · have h' : p ∣ k := Int.natCast_dvd_natCast.mp h
    have := Nat.le_of_dvd hk h'
    omega

/-- **Algebraic part.** If `α` is algebraic over `ℚ` and `1 + e^α = 0`, there are an integer
polynomial `f` with `f(0) ≠ 0` and a positive integer `k` with `∑_{r ∈ roots f} e^r + k = 0`. -/
theorem exists_int_poly (α : ℂ) (hα : IsAlgebraic ℚ α) (hexp : 1 + Complex.exp α = 0) :
    ∃ f : ℤ[X], f.eval 0 ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧
      ((f.aroots ℂ).map Complex.exp).sum + (k : ℂ) = 0 := by
  classical
  have hαi : IsIntegral ℚ α := hα.isIntegral
  have hq0 : minpoly ℚ α ≠ 0 := minpoly.ne_zero hαi
  have hqsep : (minpoly ℚ α).Separable := (minpoly.irreducible hαi).separable
  let L := (minpoly ℚ α).SplittingField
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hqsep
  let ι : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hιinj : Function.Injective ι := ι.toRingHom.injective
  have hsplit : ((minpoly ℚ α).map (algebraMap ℚ L)).Splits :=
    IsSplittingField.splits (L := L) (minpoly ℚ α)
  -- the conjugates of `α` in `L`
  let s : Finset L := ((minpoly ℚ α).rootSet L).toFinset
  have hmem : ∀ x : L, x ∈ s ↔ aeval x (minpoly ℚ α) = 0 := by
    intro x
    simp only [s, Set.mem_toFinset, mem_rootSet, hq0, ne_eq, not_false_eq_true, true_and]
  obtain ⟨r, hr, hrα⟩ : ∃ r ∈ (minpoly ℚ α).rootSet L, ι r = α := by
    have h : α ∈ (minpoly ℚ α).rootSet ℂ := mem_rootSet.mpr ⟨hq0, minpoly.aeval ℚ α⟩
    rw [← hsplit.image_rootSet ι] at h
    exact h
  have hrs : r ∈ s := Set.mem_toFinset.mpr hr
  -- every automorphism permutes the conjugates
  have hstab : ∀ σ : L ≃ₐ[ℚ] L, s.image σ = s := by
    intro σ
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hmem] at hx ⊢
      rw [Polynomial.aeval_algHom_apply, hx, map_zero]
    · rw [Finset.card_image_of_injective _ σ.injective]
  -- subset sums and the polynomial of the nonzero subset sums
  let β : Finset L → L := fun T => ∑ x ∈ T, x
  let F : L → L[X] := fun y => if y = 0 then 1 else X - C y
  let PL : L[X] := ∏ T ∈ s.powerset, F (β T)
  have hσβ : ∀ (σ : L ≃ₐ[ℚ] L) (T : Finset L), σ (β T) = β (T.image σ) := by
    intro σ T
    simp only [β, map_sum]
    rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
  have hσF : ∀ (σ : L ≃ₐ[ℚ] L) (y : L), (F y).map (σ : L →+* L) = F (σ y) := by
    intro σ y
    by_cases hy : y = 0
    · simp [F, hy]
    · have hσy : σ y ≠ 0 := fun h => hy (σ.injective (h.trans (map_zero σ).symm))
      simp [F, hy, hσy]
  have hfix : ∀ σ : L ≃ₐ[ℚ] L, PL.map (σ : L →+* L) = PL := by
    intro σ
    simp only [PL, Polynomial.map_prod, hσF, hσβ]
    refine Finset.prod_nbij' (fun T => T.image σ) (fun T => T.image σ.symm) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro T hT
      rw [Finset.mem_powerset] at hT ⊢
      rw [← hstab σ]
      exact Finset.image_subset_image hT
    · intro T hT
      rw [Finset.mem_powerset] at hT ⊢
      rw [← hstab σ.symm]
      exact Finset.image_subset_image hT
    · intro T _
      simp [Finset.image_image, Function.comp_def]
    · intro T _
      simp [Finset.image_image, Function.comp_def]
  -- so its coefficients are rational
  have hlifts : PL ∈ Polynomial.lifts (algebraMap ℚ L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have h := congrArg (fun P : L[X] => P.coeff i) (hfix σ)
    simpa [Polynomial.coeff_map] using h
  obtain ⟨Q0, hQ0⟩ := (Polynomial.mem_lifts PL).mp hlifts
  -- clear denominators
  obtain ⟨b, hb, hfb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) Q0
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  set f : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q0 with hf_def
  -- the complex picture
  let γ : Finset L → ℂ := fun T => ι (β T)
  let FC : ℂ → ℂ[X] := fun y => if y = 0 then 1 else X - C y
  let PC : ℂ[X] := ∏ T ∈ s.powerset, FC (γ T)
  have hPC : PL.map (ι : L →+* ℂ) = PC := by
    simp only [PL, PC, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun T _ => ?_
    by_cases hy : β T = 0
    · have hγ : γ T = 0 := by simp [γ, hy]
      simp [F, FC, hy, hγ]
    · have hγ : γ T ≠ 0 := fun h => hy (hιinj (h.trans (map_zero ι).symm))
      simp [F, FC, hy, hγ, γ]
  set cb : ℂ := algebraMap ℚ ℂ (algebraMap ℤ ℚ b) with hcb_def
  have hcb : cb ≠ 0 := by simpa [hcb_def] using hb0
  have hfC : f.map (algebraMap ℤ ℂ) = C cb * PC := by
    have h1 : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have h2 : Q0.map (algebraMap ℚ ℂ) = PL.map (ι : L →+* ℂ) := by
      rw [← hQ0, Polynomial.map_map]
      congr 1
      exact (ι.comp_algebraMap).symm
    rw [h1, hfb, ← algebraMap_smul ℚ b Q0, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
      Polynomial.map_C, h2, hPC]
  have hPC0 : PC ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun T _ => ?_
    simp only [FC]
    split_ifs
    · exact one_ne_zero
    · exact X_sub_C_ne_zero _
  -- the roots of `f` are the nonzero subset sums
  have hroots : f.aroots ℂ = s.powerset.val.bind
      (fun T => if γ T = 0 then (0 : Multiset ℂ) else {γ T}) := by
    rw [aroots_def, hfC, roots_C_mul _ hcb, roots_prod _ _ hPC0]
    congr 1
    funext T
    simp only [FC]
    split_ifs
    · exact roots_one
    · exact roots_X_sub_C _
  -- the vanishing exponential sum over all subsets
  have hprod : ∏ x ∈ s, (Complex.exp (ι x) + 1) = 0 :=
    Finset.prod_eq_zero hrs (by rw [hrα, add_comm]; exact hexp)
  have hall : ∑ T ∈ s.powerset, Complex.exp (γ T) = 0 := by
    rw [← hprod, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp [γ, β, map_sum, Complex.exp_sum]
  have hE : ((f.aroots ℂ).map Complex.exp).sum =
      ∑ T ∈ s.powerset, (if γ T = 0 then (0 : ℂ) else Complex.exp (γ T)) := by
    rw [hroots, Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun T _ => ?_
    split_ifs <;> simp
  have hsplit2 : ∑ T ∈ s.powerset, Complex.exp (γ T) =
      ∑ T ∈ s.powerset, (if γ T = 0 then (0 : ℂ) else Complex.exp (γ T)) +
        ∑ T ∈ s.powerset, (if γ T = 0 then (1 : ℂ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with h
    · simp [h]
    · simp
  refine ⟨f, ?_, (s.powerset.filter (fun T => γ T = 0)).card, ?_, ?_⟩
  · intro h0
    have hne : (C cb * PC).eval 0 ≠ 0 := by
      rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero hcb (Finset.prod_ne_zero_iff.mpr fun T _ => ?_)
      simp only [FC]
      split_ifs with h
      · simp
      · simpa using h
    apply hne
    rw [← hfC, eval_zero_map, h0, map_zero]
  · refine Finset.card_pos.mpr ⟨∅, ?_⟩
    simp [γ, β]
  · rw [hE]
    have h := hall
    rw [hsplit2, Finset.sum_boole] at h
    exact h

/-- **Lindemann's theorem (1882).** `π` is transcendental over `ℚ`. Proved here in full; it
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. -/
theorem transcendental_pi : Transcendental ℚ Real.pi := by
  show ¬ IsAlgebraic ℚ Real.pi
  intro hπ
  have h1 : IsAlgebraic ℚ (Real.pi : ℂ) := by
    simpa using (IsAlgebraic.algebraMap hπ : IsAlgebraic ℚ (algebraMap ℝ ℂ Real.pi))
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · intro h
      have h' := congrArg (Polynomial.eval 0) h
      simp at h'
    · simp
  have hα : IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I) := h1.mul hI
  obtain ⟨f, hf0, k, hk, hsum⟩ :=
    exists_int_poly _ hα (by rw [Complex.exp_pi_mul_I]; ring)
  exact false_of_exp_sum f hf0 k hk hsum

end PiTranscendence
end GrothendieckPeriod
