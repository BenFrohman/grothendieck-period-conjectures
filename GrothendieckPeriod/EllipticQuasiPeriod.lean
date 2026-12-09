/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import GrothendieckPeriod.EllipticZeta

/-!
# ζ′ = −℘ and the quasi-periodicity of the Weierstrass ζ-function

Stage 1 of the formalization path toward Chudnovsky's theorem, continued.

* `PeriodPair.hasDerivAt_zeta`: off the lattice, `ζ′ = −℘` (Mathlib's `℘`).
* `PeriodPair.zeta_add_coe_of_half_notMem`: for a lattice vector `l` with `l/2 ∉ Λ`,
  `ζ(z + l) = ζ(z) + 2 ζ(l/2)` for every `z ∉ Λ`.
* `PeriodPair.zeta_add_ω₁`, `PeriodPair.zeta_add_ω₂`: `ζ(z + ωᵢ) = ζ(z) + ηᵢ` with
  `ηᵢ = 2 ζ(ωᵢ/2)` (`PeriodPair.eta₁`, `PeriodPair.eta₂`), for every `z ∉ Λ`.

The proof of quasi-periodicity: `z ↦ ζ(z + l) − ζ(z)` has derivative `−℘(z + l) + ℘(z) = 0` on the
connected open set `ℂ ∖ Λ`, so it is constant there; at `z = −l/2` its value is
`ζ(l/2) − ζ(−l/2) = 2 ζ(l/2)` because `ζ` is odd.
-/

noncomputable section

open Filter Topology

set_option maxHeartbeats 1000000

namespace PeriodPair

variable (L : PeriodPair)

/-- The derivative of the summand `zetaTerm l`: `1/l² − 1/(z − l)²` for `l ≠ 0`, and `0` for
`l = 0`. -/
def zetaTermDeriv (l : L.lattice) (z : ℂ) : ℂ :=
  if (l : ℂ) = 0 then 0 else 1 / (l : ℂ) ^ 2 - 1 / (z - l) ^ 2

lemma hasDerivAt_zetaTerm (l : L.lattice) (z : ℂ) (hz : z ≠ l) :
    HasDerivAt (L.zetaTerm l) (L.zetaTermDeriv l z) z := by
  by_cases hl : (l : ℂ) = 0
  · have h : L.zetaTerm l = fun _ => 0 := by
      funext w
      simp only [zetaTerm, hl, ↓reduceIte]
    rw [h]
    simp only [zetaTermDeriv, hl, ↓reduceIte]
    exact hasDerivAt_const z 0
  · have h : L.zetaTerm l = fun w => w ^ 2 / ((w - l) * (l : ℂ) ^ 2) := by
      funext w
      simp only [zetaTerm, hl, ↓reduceIte]
    have hzl : z - l ≠ 0 := sub_ne_zero.mpr hz
    have h1 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have h2 : HasDerivAt (fun w : ℂ => (w - l) * (l : ℂ) ^ 2) ((l : ℂ) ^ 2) z := by
      simpa using ((hasDerivAt_id' z).sub_const (l : ℂ)).mul_const ((l : ℂ) ^ 2)
    have h3 := h1.fun_div h2 (mul_ne_zero hzl (pow_ne_zero 2 hl))
    rw [h]
    simp only [zetaTermDeriv, hl, ↓reduceIte]
    convert h3 using 1
    first | (field_simp; ring) | field_simp | ring

/-- The termwise-differentiated series sums to `1/z² − ℘(z)`. -/
lemma hasSum_zetaTermDeriv (z : ℂ) :
    HasSum (fun l : L.lattice => L.zetaTermDeriv l z) (1 / z ^ 2 - L.weierstrassP z) := by
  have h1 := (L.hasSum_weierstrassP z).neg
  have h2 : HasSum (fun l : L.lattice => if l = 0 then 1 / z ^ 2 else 0) (1 / z ^ 2) :=
    hasSum_ite_eq 0 _
  convert h1.add h2 using 1
  · funext l
    by_cases hl : (l : ℂ) = 0
    · have hl' : l = 0 := Subtype.ext (by simpa using hl)
      simp [zetaTermDeriv, hl, hl'] <;> ring
    · have hl' : l ≠ 0 := fun h => hl (by simp [h])
      simp [zetaTermDeriv, hl, hl'] <;> ring
  · ring

/-- Off the lattice, the ζ-series (without `1/z`) has derivative `1/z² − ℘(z)`. -/
lemma hasDerivAt_tsum_zetaTerm (x : ℂ) (hx : x ∉ L.lattice) :
    HasDerivAt (fun z => ∑' l : L.lattice, L.zetaTerm l z) (1 / x ^ 2 - L.weierstrassP x) x := by
  have hU : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  have hD := (L.hasSumLocallyUniformly_zetaTerm.tendstoLocallyUniformlyOn
    (s := (L.latticeᶜ : Set ℂ))).deriv
    (.of_forall fun _ ↦ .fun_sum fun i _ ↦ L.differentiableOn_zetaTerm i) hU
  have h1 := hD.tendsto_at hx
  have hterm : ∀ s : Finset L.lattice,
      (deriv ∘ fun (s : Finset L.lattice) (z : ℂ) => ∑ i ∈ s, L.zetaTerm i z) s x =
        ∑ i ∈ s, L.zetaTermDeriv i x := by
    intro s
    simp only [Function.comp_apply]
    refine (HasDerivAt.fun_sum fun i _ => L.hasDerivAt_zetaTerm i x ?_).deriv
    intro h
    apply hx
    rw [h]
    exact i.2
  have h2 : Tendsto (fun s : Finset L.lattice => ∑ i ∈ s, L.zetaTermDeriv i x) atTop
      (𝓝 (1 / x ^ 2 - L.weierstrassP x)) := L.hasSum_zetaTermDeriv x
  have hdx : deriv (fun z => ∑' l : L.lattice, L.zetaTerm l z) x = 1 / x ^ 2 - L.weierstrassP x :=
    tendsto_nhds_unique (h1.congr hterm) h2
  have hdiff : DifferentiableAt ℂ (fun z => ∑' l : L.lattice, L.zetaTerm l z) x :=
    (L.differentiableOn_tsum_zetaTerm x hx).differentiableAt (hU.mem_nhds hx)
  rw [← hdx]
  exact hdiff.hasDerivAt

/-- **ζ′ = −℘** off the lattice. -/
lemma hasDerivAt_zeta (x : ℂ) (hx : x ∉ L.lattice) :
    HasDerivAt L.zeta (-L.weierstrassP x) x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_mem _)
  have h1 : HasDerivAt (fun z : ℂ => 1 / z) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx0
  have h := h1.fun_add (L.hasDerivAt_tsum_zetaTerm x hx)
  show HasDerivAt (fun z => 1 / z + ∑' l : L.lattice, L.zetaTerm l z) _ x
  convert h using 1
  ring

lemma deriv_zeta (x : ℂ) (hx : x ∉ L.lattice) : deriv L.zeta x = -L.weierstrassP x :=
  (L.hasDerivAt_zeta x hx).deriv

/-- **Quasi-periodicity.** For a lattice vector `l` with `l/2 ∉ Λ` and every `z ∉ Λ`,
`ζ(z + l) = ζ(z) + 2 ζ(l/2)`. -/
theorem zeta_add_coe_of_half_notMem (l : L.lattice) (hl : (l : ℂ) / 2 ∉ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : L.zeta (z + l) = L.zeta z + 2 * L.zeta ((l : ℂ) / 2) := by
  have hU : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  have hc : (L.lattice : Set ℂ).Countable := countable_of_Lindelof_of_discrete (X := L.lattice)
  have hconn : IsPreconnected (L.latticeᶜ : Set ℂ) :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hc).2
  have hderiv : ∀ w ∈ (L.latticeᶜ : Set ℂ),
      HasDerivAt (fun w => L.zeta (w + l) - L.zeta w) 0 w := by
    intro w hw
    have hw' : w + l ∉ L.lattice := fun h => hw (by simpa using sub_mem h l.2)
    have h := ((L.hasDerivAt_zeta (w + l) hw').comp_add_const w l).fun_sub (L.hasDerivAt_zeta w hw)
    simpa [L.weierstrassP_add_coe] using h
  have hhalf : -((l : ℂ) / 2) ∈ (L.latticeᶜ : Set ℂ) := fun h => hl (by simpa using neg_mem h)
  have key := hU.is_const_of_deriv_eq_zero hconn
    (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hderiv w hw).deriv) hz hhalf
  have e1 : -((l : ℂ) / 2) + l = (l : ℂ) / 2 := by ring
  try dsimp only at key
  rw [e1, L.zeta_neg] at key
  linear_combination key

/-- The quasi-period `η₁ = 2 ζ(ω₁/2)`. -/
def eta₁ : ℂ := 2 * L.zeta (L.ω₁ / 2)

/-- The quasi-period `η₂ = 2 ζ(ω₂/2)`. -/
def eta₂ : ℂ := 2 * L.zeta (L.ω₂ / 2)

/-- `ζ(z + ω₁) = ζ(z) + η₁` for `z ∉ Λ`. -/
theorem zeta_add_ω₁ (z : ℂ) (hz : z ∉ L.lattice) : L.zeta (z + L.ω₁) = L.zeta z + L.eta₁ :=
  L.zeta_add_coe_of_half_notMem ⟨L.ω₁, L.ω₁_mem_lattice⟩ L.ω₁_div_two_notMem_lattice z hz

/-- `ζ(z + ω₂) = ζ(z) + η₂` for `z ∉ Λ`. -/
theorem zeta_add_ω₂ (z : ℂ) (hz : z ∉ L.lattice) : L.zeta (z + L.ω₂) = L.zeta z + L.eta₂ :=
  L.zeta_add_coe_of_half_notMem ⟨L.ω₂, L.ω₂_mem_lattice⟩ L.ω₂_div_two_notMem_lattice z hz

end PeriodPair
