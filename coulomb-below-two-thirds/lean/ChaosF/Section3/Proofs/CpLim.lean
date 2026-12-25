module

public import ChaosF.Section3.Proofs.CpPreA
public import ChaosF.Section3.Proofs.CpTime

/-! # Part F, Section 3: one-sided limits of the velocity Hessian of `cp_g` (FILE CpLim, prefix `cp_`)

`CpLimPos` is the statement `CpLimStmt` of CpPreA with the positivity hypotheses `0 < ε`, `U ≠ 0`
(needed for the smoothness of the box terms); `cp_lim` proves it.  The one-sided limits are the
values of `Λ ∘ D²_v` at the active slabs on each side of `τ`, where `Λ` is the curry isometry
`cp_Lam`.  `cp_jump_pos` is the Hessian jump bound of CpPreA with `cp_lim` in place of `CpLimStmt`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The curry isometry from bilinear maps on `Pos` to `Pos →L Pos →L ℝ`. -/
noncomputable def cp_Lam : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Pos) ℝ ≃ₗᵢ[ℝ]
    (Pos →L[ℝ] Pos →L[ℝ] ℝ) :=
  (continuousMultilinearCurryRightEquiv' ℝ 1 Pos ℝ).trans
    (continuousMultilinearCurryFin1 ℝ Pos (Pos →L[ℝ] ℝ))

lemma cp_iter_two (f : Pos → ℝ) (v : Pos) :
    fderiv ℝ (fun v₁ => fderiv ℝ f v₁) v = cp_Lam (iteratedFDeriv ℝ 2 f v) := by
  ext y z
  simp [cp_Lam, continuousMultilinearCurryFin1_apply, iteratedFDeriv_two_apply]

/-- The slices of a box term are smooth. -/
lemma cp_slice_smooth {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a w σ : ℝ) (e : cp_Lat)
    (q : ℝ × Pos × Pos) (x : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v' : Pos => cp_Term ε U a w σ e q (x, v')) :=
  (cp_Term_slice hε hU a w σ e q).comp (contDiff_const.prodMk contDiff_id)

/-- The second derivative of a finite sum (pointwise). -/
lemma cp_iter2_sum {ι : Type*} (T : Finset ι) (f : ι → Pos → ℝ)
    (hf : ∀ j ∈ T, ContDiff ℝ (⊤ : ℕ∞) (f j)) (v : Pos) :
    iteratedFDeriv ℝ 2 (fun y => ∑ j ∈ T, f j y) v = ∑ j ∈ T, iteratedFDeriv ℝ 2 (f j) v := by
  have h : (fun y => ∑ j ∈ T, f j y) = ∑ j ∈ T, f j := by
    funext y
    simp [Finset.sum_apply]
  rw [h, iteratedFDeriv_sum_apply (fun j hj => (hf j hj).contDiffAt.of_le (by simp))]

/-- The active-slab representation of `D²_v cp_g`, with the slab set `S`. -/
noncomputable def cp_F (ε U s w : ℝ) (σ a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (S : Finset ℕ) (u : ℝ) (x v : Pos) : Pos →L[ℝ] Pos →L[ℝ] ℝ :=
  cp_Lam (iteratedFDeriv ℝ 2 (fun v' : Pos => (s ^ 2) •
    (∑ m ∈ S, ∑ e ∈ 𝒞 m, cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) (x, v'))) v)

/-- One box term: the second derivative is continuous in the time, at a point of continuity of the
source. -/
lemma cp_term_cont {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a w σ : ℝ) (e : cp_Lat) (x v : Pos)
    (X V : ℝ → Pos) (τ : ℝ) (hX : ContinuousAt X τ) (hV : ContinuousAt V τ) :
    ContinuousAt (fun u => iteratedFDeriv ℝ 2
      (fun v' : Pos => cp_Term ε U a w σ e (u, X u, V u) (x, v')) v) τ := by
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun pz : ((ℝ × Pos × Pos) × Pos) × Pos =>
      ((pz.1.1, (pz.1.2, pz.2)) : (ℝ × Pos × Pos) × Phase)) := by fun_prop
  have hcont := (cp_Term_smooth hε hU a w σ e).comp hG
  have hit := (cp_iter_contDiff
    (fun (p : ((ℝ × Pos × Pos) × Pos)) (v' : Pos) => cp_Term ε U a w σ e p.1 (p.2, v')) hcont 2).continuous
  have hc : ContinuousAt (fun u : ℝ => ((((u, (X u, V u))), x), v)) τ :=
    ((((continuousAt_id.prodMk (hX.prodMk hV)).prodMk continuousAt_const).prodMk continuousAt_const))
  have hf : ContinuousAt (fun pz : ((ℝ × Pos × Pos) × Pos) × Pos =>
      iteratedFDeriv ℝ 2 (fun v' : Pos => cp_Term ε U a w σ e pz.1.1 (pz.1.2, v')) pz.2)
      (((τ, (X τ, V τ)), x), v) := hit.continuousAt
  exact ContinuousAt.comp (f := fun u : ℝ => (((u, (X u, V u)), x), v)) (x := τ) hf hc

/-- Continuity of the active-slab representation at a time where the sources are continuous. -/
lemma cp_F_cont {ε U : ℝ} (s w : ℝ) (hε : 0 < ε) (hU : U ≠ 0) (σ a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (S : Finset ℕ) (τ : ℝ)
    (hc : ∀ m ∈ S, ∀ e ∈ 𝒞 m, ContinuousAt (X m e) τ ∧ ContinuousAt (V m e) τ) (x v : Pos) :
    ContinuousAt (fun u => cp_F ε U s w σ a 𝒞 X V S u x v) τ := by
  have hK : ContinuousAt (fun u => iteratedFDeriv ℝ 2 (fun v' : Pos => (s ^ 2) •
      (∑ m ∈ S, ∑ e ∈ 𝒞 m, cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) (x, v'))) v) τ := by
    have hfun : ∀ u : ℝ, iteratedFDeriv ℝ 2 (fun v' : Pos => (s ^ 2) •
        (∑ m ∈ S, ∑ e ∈ 𝒞 m, cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) (x, v'))) v
        = (s ^ 2) • ∑ m ∈ S, ∑ e ∈ 𝒞 m,
          iteratedFDeriv ℝ 2 (fun v' : Pos => cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u)
            (x, v')) v := by
      intro u
      have hsm : ∀ m ∈ S, ContDiff ℝ (⊤ : ℕ∞) (fun v' : Pos => ∑ e ∈ 𝒞 m,
          cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) (x, v')) := fun m _ =>
        ContDiff.sum fun e _ => cp_slice_smooth hε hU _ _ _ e _ x
      rw [iteratedFDeriv_const_smul_apply' ((ContDiff.sum hsm).contDiffAt.of_le (by simp))]
      congr 1
      rw [cp_iter2_sum S (fun m v' => ∑ e ∈ 𝒞 m,
          cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) (x, v')) hsm v]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact cp_iter2_sum (𝒞 m) (fun e v' => cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u)
        (x, v')) (fun e _ => cp_slice_smooth hε hU _ _ _ e _ x) v
    refine ContinuousAt.congr ?_ (Filter.Eventually.of_forall fun u => (hfun u).symm)
    have hsum : ContinuousAt (fun u => ∑ m ∈ S, ∑ e ∈ 𝒞 m,
        iteratedFDeriv ℝ 2 (fun v' : Pos => cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u)
          (x, v')) v) τ := by
      refine tendsto_finsetSum S fun m hm => tendsto_finsetSum (𝒞 m) fun e he => ?_
      exact cp_term_cont hε hU (a m) w (σ m) e x v (X m e) (V m e) τ (hc m hm e he).1 (hc m hm e he).2
    exact hsum.const_smul (s ^ 2)
  exact (cp_Lam.continuous.continuousAt).comp hK

/-- Right-hand eventual membership in a slab. -/
lemma cp_mem_right (a b τ : ℝ) : ∀ᶠ u in 𝓝[>] τ, (u ∈ Ico a b ↔ (a ≤ τ ∧ τ < b)) := by
  by_cases h1 : a ≤ τ
  · by_cases h2 : τ < b
    · have hb : ∀ᶠ u in 𝓝[>] τ, u < b := nhdsWithin_le_nhds (Iio_mem_nhds h2)
      filter_upwards [hb, self_mem_nhdsWithin] with u hu1 hu2
      have hu2' : τ < u := hu2
      exact ⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨le_trans h1 (le_of_lt hu2'), hu1⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : τ < u := hu
      exact ⟨fun h => absurd (lt_of_lt_of_le h.2 (not_lt.1 h2)) (not_lt.2 hu'.le),
        fun h => absurd h.2 h2⟩
  · have ha : ∀ᶠ u in 𝓝[>] τ, u < a := nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 h1))
    filter_upwards [ha] with u hu1
    exact ⟨fun h => absurd h.1 (not_le.2 hu1), fun h => absurd h.1 h1⟩

/-- Left-hand eventual membership in a slab. -/
lemma cp_mem_left (a b τ : ℝ) : ∀ᶠ u in 𝓝[<] τ, (u ∈ Ico a b ↔ (a < τ ∧ τ ≤ b)) := by
  by_cases h1 : a < τ
  · by_cases h2 : τ ≤ b
    · have ha : ∀ᶠ u in 𝓝[<] τ, a < u := nhdsWithin_le_nhds (Ioi_mem_nhds h1)
      filter_upwards [ha, self_mem_nhdsWithin] with u hu1 hu2
      have hu2' : u < τ := hu2
      exact ⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨le_of_lt hu1, lt_of_lt_of_le hu2' h2⟩⟩
    · have hb : ∀ᶠ u in 𝓝[<] τ, b < u := nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 h2))
      filter_upwards [hb] with u hu1
      exact ⟨fun h => absurd h.2 (not_lt.2 hu1.le), fun h => absurd h.2 h2⟩
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u < τ := hu
    exact ⟨fun h => absurd (lt_of_le_of_lt h.1 hu') h1, fun h => absurd h.1 h1⟩

lemma cp_hg_eq (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v : Pos) :
    Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v
      = cp_F ε U s w σ a 𝒞 X V (M.filter (fun m => u ∈ Ico (σ m) (σ' m))) u x v := by
  show fderiv ℝ (fun v₁ => fderiv ℝ (fun v₂ => cp_g ε U s w M σ σ' a 𝒞 X V u x v₂) v₁) v = _
  rw [cp_iter_two]
  rfl

/-- The statement `CpLimStmt` with the positivity hypotheses. -/
def CpLimPos : Prop :=
  ∀ (ε U w s : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (τ : ℝ), 0 < ε → U ≠ 0 → (∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousAt (X m e) τ ∧ ContinuousAt (V m e) τ) →
    ∀ x v : Pos, ∃ Lp Lm : Pos →L[ℝ] Pos →L[ℝ] ℝ,
      Tendsto (fun u => Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v)
        (𝓝[>] τ) (𝓝 Lp) ∧
      Tendsto (fun u => Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v)
        (𝓝[<] τ) (𝓝 Lm) ∧
      (τ ∉ M.image σ ∪ M.image σ' → Lp = Lm)

theorem cp_lim : CpLimPos := by
  intro ε U w s M σ σ' a 𝒞 X V τ hε hU hc x v
  refine ⟨cp_F ε U s w σ a 𝒞 X V (M.filter (fun m => σ m ≤ τ ∧ τ < σ' m)) τ x v,
    cp_F ε U s w σ a 𝒞 X V (M.filter (fun m => σ m < τ ∧ τ ≤ σ' m)) τ x v, ?_, ?_, ?_⟩
  · have hev : ∀ᶠ u in 𝓝[>] τ, M.filter (fun m => u ∈ Ico (σ m) (σ' m))
        = M.filter (fun m => σ m ≤ τ ∧ τ < σ' m) := by
      filter_upwards [(eventually_all_finset M).2 (fun m _ => cp_mem_right (σ m) (σ' m) τ)] with u hu
      exact Finset.filter_congr (fun m hm => hu m hm)
    have hcont := cp_F_cont s w hε hU σ a 𝒞 X V (M.filter (fun m => σ m ≤ τ ∧ τ < σ' m)) τ
      (fun m hm e he => hc m (Finset.mem_filter.1 hm).1 e he) x v
    refine Tendsto.congr' ?_ (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hev] with u hu
    rw [cp_hg_eq, hu]
  · have hev : ∀ᶠ u in 𝓝[<] τ, M.filter (fun m => u ∈ Ico (σ m) (σ' m))
        = M.filter (fun m => σ m < τ ∧ τ ≤ σ' m) := by
      filter_upwards [(eventually_all_finset M).2 (fun m _ => cp_mem_left (σ m) (σ' m) τ)] with u hu
      exact Finset.filter_congr (fun m hm => hu m hm)
    have hcont := cp_F_cont s w hε hU σ a 𝒞 X V (M.filter (fun m => σ m < τ ∧ τ ≤ σ' m)) τ
      (fun m hm e he => hc m (Finset.mem_filter.1 hm).1 e he) x v
    refine Tendsto.congr' ?_ (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hev] with u hu
    rw [cp_hg_eq, hu]
  · intro hτ
    have hsame : M.filter (fun m => σ m ≤ τ ∧ τ < σ' m) = M.filter (fun m => σ m < τ ∧ τ ≤ σ' m) := by
      refine Finset.filter_congr fun m hm => ?_
      have h1 : σ m ≠ τ := fun h => hτ (by simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨m, hm, h⟩)
      have h2 : σ' m ≠ τ := fun h => hτ (by simp only [Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨m, hm, h⟩)
      constructor
      · rintro ⟨p, q⟩
        exact ⟨lt_of_le_of_ne p h1, q.le⟩
      · rintro ⟨p, q⟩
        exact ⟨p.le, lt_of_le_of_ne q (Ne.symm h2)⟩
    simp only [hsame]

/-- The Hessian jump of `cp_g` is bounded by `C Λ s²/(U w²)` and vanishes off the slab endpoints
(the statement of `cp_pre_jump`, with `cp_lim` in place of `CpLimStmt`). -/
theorem cp_jump_pos : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s : ℝ) (M : Finset ℕ)
    (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (R Λ τ : ℝ) (x v : Pos),
    cp_Slabs ε U w M σ σ' a → (∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousAt (X m e) τ ∧ ContinuousAt (V m e) τ) →
    (∀ u : ℝ, ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) → 1 + Real.log (2 + 2 * R / ε) ≤ Λ → ‖x‖ ≤ R →
    ‖Work.jump (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ x v‖
        ≤ C * Λ * s ^ 2 / (U * w ^ 2) ∧
      (τ ∉ M.image σ ∪ M.image σ' →
        Work.jump (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ x v = 0) := by
  obtain ⟨Cp, hCp0, hCp⟩ := cp_pre_Cg
  refine ⟨2 * Cp, by linarith, fun ε U w s M σ σ' a 𝒞 X V R Λ τ x v hS hc hXb hΛ hx => ?_⟩
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  have hB : ∀ u : ℝ, ‖Work.Hg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v‖
      ≤ Cp * Λ * s ^ 2 / (U * w ^ 2) := by
    intro u
    have h := hCp ε U w s M σ σ' a 𝒞 X V R Λ hS hΛ u (hXb u) x v hx 0 le_rfl
    simp only [zero_mul, add_zero, zero_div, mul_one] at h
    exact h
  obtain ⟨Lp, Lm, hp, hm, heq⟩ := cp_lim ε U w s M σ σ' a 𝒞 X V τ hε hU.ne' hc x v
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hΛ1 : 0 ≤ Λ := by
    have : 0 ≤ Real.log (2 + 2 * R / ε) := by
      apply Real.log_nonneg
      have : 0 ≤ 2 * R / ε := by positivity
      linarith
    linarith
  have hBnn : 0 ≤ Cp * Λ * s ^ 2 / (U * w ^ 2) := by
    have := hCp0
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
