module

public import ChaosF.Section3.Proofs.CpHessG
public import ChaosF.Section3.Proofs.CpHessF
public import ChaosF.Section3.Proofs.CpTest
public import ChaosF.Section3.WorkDefs
public import ChaosF.Section3.SparseDefs

/-! # Part F, Section 3: pointwise facts for the signed estimate (FILE CpPreA, prefix `cp_`)

Pointwise facts about the test function `g = cp_g` used in `cp_pre`:
* `cp_t5`: the transport bound of the second velocity derivative (`cp_t5_of cp_d0`);
* `cp_pre_Cg`: the bound of `‖H_g‖ + Uu ‖D³_v g‖` (the box hypothesis of `Work.SignedUnif`);
* `cp_pre_pair`: `|x| · pairF ≤ C (charge/ε) μ(|x|/ε)` for the core force of a cutoff `ζ`;
* `cp_pre_jump`: the bound of the Hessian jump, from the one-sided limit statement `CpLimStmt`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The transport bound of the velocity Hessian, with the time derivative `cp_d0`. -/
theorem cp_t5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s Vb Λ R2 L : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos)
    (u : ℝ) (x v : Pos), cp_Slabs ε U w M σ σ' a → 0 ≤ Vb → 1 ≤ Λ →
      1 + Real.log (1 + R2 / ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
      (∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e) u) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e) u) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖x - X m e u‖ ≤ R2) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Vd m e‖ ≤ Vb) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Xd m e - V m e u‖ ≤ U) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖w • (mx_pt e).2 - V m e u‖ ≤ 8 * U) →
      ‖Work.DHg (fun u z => cp_g ε U s w M σ σ' a 𝒞 X V u z.1 z.2) u x v‖ ≤
        C * Λ * (cp_Qp ε s w M σ σ' a 𝒞 X u x v / w ^ 2 + s ^ 2 *
          ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
            ((a m)⁻¹ / (U * w ^ 2) + Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2))) :=
  cp_t5_of cp_d0

/-- The bound of `‖H_g‖ + Uu ‖D³_v g‖` for the test function `cp_g` on a box of positions. -/
theorem cp_pre_Cg : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (R Λ : ℝ), cp_Slabs ε U w M σ σ' a →
    1 + Real.log (2 + 2 * R / ε) ≤ Λ → ∀ u : ℝ, (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) →
    ∀ (x v : Pos), ‖x‖ ≤ R → ∀ Uu : ℝ, 0 ≤ Uu →
    ‖Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v‖
      + Uu * ‖iteratedFDeriv ℝ 3 (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u x v) v‖
      ≤ C * Λ * s ^ 2 / (U * w ^ 2) * (1 + Uu / w) := by
  obtain ⟨C, hC⟩ := cp_g_deriv
  refine ⟨max C 0, le_max_right _ _, fun ε U w s M σ σ' a 𝒞 X V R Λ hS hΛ u hXb x v hx Uu hUu => ?_⟩
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hx
  have hL0 : 0 ≤ Real.log (2 + 2 * R / ε) := by
    apply Real.log_nonneg
    have : 0 ≤ 2 * R / ε := by positivity
    linarith
  have hLΛ : Real.log (2 + 2 * R / ε) ≤ Λ := by linarith
  have h2 := hC ε U w s M σ σ' a 𝒞 X V hS u R x v 2 (by norm_num) hx hXb
  have h3 := hC ε U w s M σ σ' a 𝒞 X V hS u R x v 3 (by norm_num) hx hXb
  have hH : ‖Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v‖
      = ‖iteratedFDeriv ℝ 2 (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u x v) v‖ :=
    cp_norm_fderiv_two _ v
  rw [hH]
  set L := Real.log (2 + 2 * R / ε) with hLdef
  set D := max C 0 with hD
  have hCD : C ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := le_max_right _ _
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hq2 : 0 ≤ U⁻¹ * (w ^ 2)⁻¹ := by positivity
  have hq3 : 0 ≤ U⁻¹ * (w ^ 3)⁻¹ := by positivity
  have hA2 : ‖iteratedFDeriv ℝ 2 (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u x v) v‖
      ≤ D * Λ * s ^ 2 * (U⁻¹ * (w ^ 2)⁻¹) := by
    refine h2.trans ?_
    have hsL : 0 ≤ s ^ 2 * L := mul_nonneg hs2 hL0
    calc C * s ^ 2 * L * (U⁻¹ * (w ^ (2 : ℕ))⁻¹)
        ≤ D * s ^ 2 * L * (U⁻¹ * (w ^ (2 : ℕ))⁻¹) := by
          apply mul_le_mul_of_nonneg_right _ hq2
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hs2) hL0
      _ ≤ D * s ^ 2 * Λ * (U⁻¹ * (w ^ (2 : ℕ))⁻¹) := by
          apply mul_le_mul_of_nonneg_right _ hq2
          exact mul_le_mul_of_nonneg_left hLΛ (mul_nonneg hD0 hs2)
      _ = D * Λ * s ^ 2 * (U⁻¹ * (w ^ 2)⁻¹) := by ring
  have hA3 : ‖iteratedFDeriv ℝ 3 (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u x v) v‖
      ≤ D * Λ * s ^ 2 * (U⁻¹ * (w ^ 3)⁻¹) := by
    refine h3.trans ?_
    have hsL : 0 ≤ s ^ 2 * L := mul_nonneg hs2 hL0
    calc C * s ^ 2 * L * (U⁻¹ * (w ^ (3 : ℕ))⁻¹)
        ≤ D * s ^ 2 * L * (U⁻¹ * (w ^ (3 : ℕ))⁻¹) := by
          apply mul_le_mul_of_nonneg_right _ hq3
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hs2) hL0
      _ ≤ D * s ^ 2 * Λ * (U⁻¹ * (w ^ (3 : ℕ))⁻¹) := by
          apply mul_le_mul_of_nonneg_right _ hq3
          exact mul_le_mul_of_nonneg_left hLΛ (mul_nonneg hD0 hs2)
      _ = D * Λ * s ^ 2 * (U⁻¹ * (w ^ 3)⁻¹) := by ring
  have hkey : D * Λ * s ^ 2 / (U * w ^ 2) * (1 + Uu / w)
      = D * Λ * s ^ 2 * (U⁻¹ * (w ^ 2)⁻¹) + Uu * (D * Λ * s ^ 2 * (U⁻¹ * (w ^ 3)⁻¹)) := by
    field_simp
  rw [hkey]
  have hUu3 : Uu * ‖iteratedFDeriv ℝ 3 (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u x v) v‖
      ≤ Uu * (D * Λ * s ^ 2 * (U⁻¹ * (w ^ 3)⁻¹)) := mul_le_mul_of_nonneg_left hA3 hUu
  linarith

/-- Core-force bound: `r (1 + r) |g(r)| ≤ 6` for `r > 0`, uniformly in the cutoff. -/
lemma cp_core_bound (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (r : ℝ) (hr : 0 < r) :
    r * (1 + r) * |coreProfile ζ r| ≤ 6 := by
  have hz := hζ.mem_Icc r hr.le
  have hσ : (0 : ℝ) ≤ 1 - sigmaStar := by
    unfold sigmaStar eta; norm_num
  have hpow2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    norm_num
  rcases le_total 1 r with h1 | h1
  · -- `r ≥ 1`: the cutoff vanishes and `g(r) = r^{-2}`
    have hcp : coreProfile ζ r = (r ^ 2)⁻¹ := by
      unfold coreProfile
      rw [hζ.zero_of_ge r h1, hpow2]
      ring
    rw [hcp, abs_of_nonneg (by positivity)]
    have hr2 : 0 < r ^ 2 := by positivity
    have : r * (1 + r) * (r ^ 2)⁻¹ = (1 + r) / r := by
      field_simp
    rw [this, div_le_iff₀ hr]
    nlinarith
  · rcases le_total r (3 / 4) with h34 | h34
    · -- `r ≤ 3/4`: the cutoff equals one and `g(r) = r^{1-σ}`
      have hcp : coreProfile ζ r = r ^ (1 - sigmaStar) := by
        unfold coreProfile
        rw [hζ.one_of_le r hr.le h34]
        ring
      have hA : r ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hr.le h1 hσ
      have hA0 : 0 ≤ r ^ (1 - sigmaStar) := Real.rpow_nonneg hr.le _
      rw [hcp, abs_of_nonneg hA0]
      nlinarith
    · -- `3/4 < r ≤ 1`: both terms are bounded
      have hA : r ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hr.le h1 hσ
      have hA0 : 0 ≤ r ^ (1 - sigmaStar) := Real.rpow_nonneg hr.le _
      have hB : (r ^ 2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        nlinarith
      have hB0 : 0 ≤ (r ^ 2)⁻¹ := by positivity
      have hcp : coreProfile ζ r = ζ r * r ^ (1 - sigmaStar) + (1 - ζ r) * (r ^ 2)⁻¹ := by
        unfold coreProfile
        rw [hpow2]
      have habs : |coreProfile ζ r| ≤ 2 := by
        rw [hcp, abs_le]
        constructor <;> nlinarith [mul_nonneg hz.1 (sub_nonneg.2 hA), mul_nonneg (sub_nonneg.2 hz.2) (sub_nonneg.2 hB),
          mul_nonneg hz.1 hA0, mul_nonneg (sub_nonneg.2 hz.2) hB0]
      have : r * (1 + r) ≤ 3 := by nlinarith
      have hc0 : 0 ≤ |coreProfile ζ r| := abs_nonneg _
      nlinarith

/-- The pair bound: `|x| · (charge · |K_ε(x)|) ≤ C (charge/ε) μ(|x|/ε)` with `μ(r) = (1+r)⁻¹`. -/
theorem cp_pre_pair : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (N : ℕ) (ε : ℝ), 0 < ε →
    ∀ x : Pos, ‖x‖ * (charge N * ‖coreForce ζ ε x‖) ≤ C * (charge N / ε) * Sparse.mu (‖x‖ / ε) := by
  refine ⟨6, by norm_num, fun ζ hζ N ε hε x => ?_⟩
  have hch : 0 ≤ charge N / ε := by
    unfold charge
    positivity
  by_cases hx : x = 0
  · subst hx
    simp only [norm_zero, zero_mul, Sparse.mu, zero_div]
    have : (0:ℝ) ≤ 6 * (charge N / ε) * (1 + 0)⁻¹ := by
      norm_num
      exact hch
    exact this
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set r := ‖x‖ / ε with hr
    have hrpos : 0 < r := div_pos hxn hε
    have hxr : ‖x‖ = ε * r := by
      rw [hr]; field_simp
    have hcf : ‖coreForce ζ ε x‖ = (ε ^ 2)⁻¹ * |coreProfile ζ r| := by
      unfold coreForce
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hε2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
        rw [Real.rpow_neg hε.le]
        norm_num
      rw [if_neg hx]
      simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hn, mul_one]
      rw [hε2, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (ε ^ 2)⁻¹)]
    have hcore := cp_core_bound ζ hζ r hrpos
    have hmu : Sparse.mu r = (1 + r)⁻¹ := rfl
    rw [hcf, hmu, hxr]
    have hbound : r * |coreProfile ζ r| ≤ 6 * (1 + r)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith [hcore]
    have hfin : ε * r * (charge N * ((ε ^ 2)⁻¹ * |coreProfile ζ r|))
        = (charge N / ε) * (r * |coreProfile ζ r|) := by
      field_simp
    rw [hfin]
    have hmul := mul_le_mul_of_nonneg_left hbound hch
    calc (charge N / ε) * (r * |coreProfile ζ r|)
        ≤ (charge N / ε) * (6 * (1 + r)⁻¹) := hmul
      _ = 6 * (charge N / ε) * (1 + r)⁻¹ := by ring

/-- The one-sided limits of `u ↦ H_g(u,x,v)` at `τ` exist when `X, V` are continuous at `τ`, and
they coincide when `τ` is not a start or end of a slab (the continuity in time of the active sum). -/
def CpLimStmt : Prop :=
  ∀ (ε U w s : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (τ : ℝ), (∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousAt (X m e) τ ∧ ContinuousAt (V m e) τ) →
    ∀ x v : Pos, ∃ Lp Lm : Pos →L[ℝ] Pos →L[ℝ] ℝ,
      Tendsto (fun u => Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v)
        (𝓝[>] τ) (𝓝 Lp) ∧
      Tendsto (fun u => Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v)
        (𝓝[<] τ) (𝓝 Lm) ∧
      (τ ∉ M.image σ ∪ M.image σ' → Lp = Lm)

/-- The Hessian jump of `cp_g` is bounded by `C Λ s²/(U w²)` and vanishes off the slab endpoints. -/
theorem cp_pre_jump (hlim : CpLimStmt) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s : ℝ) (M : Finset ℕ)
    (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (R Λ τ : ℝ) (x v : Pos),
    cp_Slabs ε U w M σ σ' a → (∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousAt (X m e) τ ∧ ContinuousAt (V m e) τ) →
    (∀ u : ℝ, ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) → 1 + Real.log (2 + 2 * R / ε) ≤ Λ → ‖x‖ ≤ R →
    ‖Work.jump (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ x v‖
        ≤ C * Λ * s ^ 2 / (U * w ^ 2) ∧
      (τ ∉ M.image σ ∪ M.image σ' →
        Work.jump (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ x v = 0) := by
  obtain ⟨Cp, hCp0, hCp⟩ := cp_pre_Cg
  refine ⟨2 * Cp, by linarith, fun ε U w s M σ σ' a 𝒞 X V R Λ τ x v hS hc hXb hΛ hx => ?_⟩
  have hB : ∀ u : ℝ, ‖Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v‖
      ≤ Cp * Λ * s ^ 2 / (U * w ^ 2) := by
    intro u
    have h := hCp ε U w s M σ σ' a 𝒞 X V R Λ hS hΛ u (hXb u) x v hx 0 le_rfl
    simp only [zero_mul, add_zero, zero_div, mul_one] at h
    exact h
  obtain ⟨Lp, Lm, hp, hm, heq⟩ := hlim ε U w s M σ σ' a 𝒞 X V τ hc x v
  have hBnn : 0 ≤ Cp * Λ * s ^ 2 / (U * w ^ 2) := by
    have := hCp0
    have hΛ1 : 0 ≤ Λ := by
      have : 0 ≤ Real.log (2 + 2 * R / ε) := by
        apply Real.log_nonneg
        have hR : 0 ≤ R := (norm_nonneg x).trans hx
        have : 0 ≤ 2 * R / ε := by
          obtain ⟨hε, _, _, _⟩ := hS.pos
          positivity
        linarith
      linarith
    obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
    positivity
  have hnp : ‖Lp‖ ≤ Cp * Λ * s ^ 2 / (U * w ^ 2) :=
    le_of_tendsto ((continuous_norm.tendsto Lp).comp hp) (eventually_nhdsWithin_of_forall fun u _ => hB u)
  have hnm : ‖Lm‖ ≤ Cp * Λ * s ^ 2 / (U * w ^ 2) :=
    le_of_tendsto ((continuous_norm.tendsto Lm).comp hm) (eventually_nhdsWithin_of_forall fun u _ => hB u)
  have hjump : Work.jump (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ x v = Lp - Lm := by
    unfold Work.jump
    rw [hp.limUnder_eq, hm.limUnder_eq]
  refine ⟨?_, fun hτ => ?_⟩
  · rw [hjump]
    calc ‖Lp - Lm‖ ≤ ‖Lp‖ + ‖Lm‖ := norm_sub_le Lp Lm
      _ ≤ Cp * Λ * s ^ 2 / (U * w ^ 2) + Cp * Λ * s ^ 2 / (U * w ^ 2) := add_le_add hnp hnm
      _ = 2 * Cp * Λ * s ^ 2 / (U * w ^ 2) := by ring
  · rw [hjump, heq hτ]
    exact sub_self Lm

end ChaosF.Proofs
