module

public import ChaosF.Section3.Proofs.CpTransB2
public import ChaosF.Section3.WorkDefs

/-! # Part F, Section 3: the time regularity clause `Work.Test` of the test function (FILE CpTime,
prefix `cp_`)

For `cp_g`: smoothness in `(x, v)` for each `u`, and on each open interval `(a, b)` free of the
jump set `J`, the z-derivatives of order `i ≤ 2` are `C¹` in `(u, z)`, provided the sources are
`C¹` on the closed intervals `[a, b]` between points of `J`. The proof uses the parametric
smoothness `cp_iter_contDiff` of the iterated derivatives of a jointly smooth family. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Joint smoothness of the `z`-iterated derivatives of a jointly smooth family `Ψ p z`. -/
theorem cp_iter_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : E → F → ℝ)
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) (fun pz : E × F => Ψ pz.1 pz.2)) (i : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun pz : E × F => iteratedFDeriv ℝ i (Ψ pz.1) pz.2) := by
  induction i with
  | zero =>
    have hf : (fun pz : E × F => iteratedFDeriv ℝ 0 (Ψ pz.1) pz.2)
        = fun pz => (continuousMultilinearCurryFin0 ℝ F ℝ).symm (Ψ pz.1 pz.2) := by
      funext pz
      rw [iteratedFDeriv_zero_eq_comp]
      rfl
    rw [hf]
    exact (continuousMultilinearCurryFin0 ℝ F ℝ).symm.contDiff.comp hΨ
  | succ i ih =>
    have hKd : ContDiff ℝ (⊤ : ℕ∞) (fun pz : E × F => iteratedFDeriv ℝ i (Ψ pz.1) pz.2) := ih
    have hdiff : ∀ p : E, ∀ z : F,
        HasFDerivAt (fun z' => iteratedFDeriv ℝ i (Ψ p) z')
          ((fderiv ℝ (fun pz : E × F => iteratedFDeriv ℝ i (Ψ pz.1) pz.2) (p, z)).comp
            (ContinuousLinearMap.inr ℝ E F)) z := by
      intro p z
      have hD : DifferentiableAt ℝ (fun pz : E × F => iteratedFDeriv ℝ i (Ψ pz.1) pz.2) (p, z) :=
        (hKd.differentiable (by simp)) _
      have hφ : HasFDerivAt (fun z' : F => ((p, z') : E × F)) (ContinuousLinearMap.inr ℝ E F) z := by
        have h1 : HasFDerivAt (fun _ : F => p) (0 : F →L[ℝ] E) z := hasFDerivAt_const p z
        have h2 : HasFDerivAt (fun z' : F => z') (ContinuousLinearMap.id ℝ F) z := hasFDerivAt_id z
        have := h1.prodMk h2
        convert this using 1
        ext <;> simp
      exact hD.hasFDerivAt.comp z hφ
    have hfun : (fun pz : E × F => iteratedFDeriv ℝ (i + 1) (Ψ pz.1) pz.2)
        = fun pz => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => F) ℝ).symm
            ((fderiv ℝ (fun pz : E × F => iteratedFDeriv ℝ i (Ψ pz.1) pz.2) pz).comp
              (ContinuousLinearMap.inr ℝ E F)) := by
      funext pz
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp only [Function.comp_apply]
      congr 1
      exact (hdiff pz.1 pz.2).fderiv
    rw [hfun]
    have hd : ContDiff ℝ (⊤ : ℕ∞)
        (fderiv ℝ (fun pz : E × F => iteratedFDeriv ℝ i (Ψ pz.1) pz.2)) :=
      hKd.fderiv_right (by simp)
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun pz : E × F =>
        (fderiv ℝ (fun pz : E × F => iteratedFDeriv ℝ i (Ψ pz.1) pz.2) pz).comp
          (ContinuousLinearMap.inr ℝ E F)) :=
      hd.clm_comp contDiff_const
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => F) ℝ).symm.contDiff.comp hc

/-- One box term of `cp_g`, with the slab parameters `a w σ e`, as a function of the source point
`q = (u, y, y')` and the phase point `z = (x, v)`. -/
noncomputable def cp_Term (ε U a w σ : ℝ) (e : cp_Lat) (q : ℝ × Pos × Pos) (z : Phase) : ℝ :=
  cp_be a w σ q.1 e z.1 z.2 * inner ℝ (mx_G ε (z.1 - q.2.1)) (mx_J U (z.2 - q.2.2))

lemma cp_Term_smooth {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a w σ : ℝ) (e : cp_Lat) :
    ContDiff ℝ (⊤ : ℕ∞) (fun pz : (ℝ × Pos × Pos) × Phase => cp_Term ε U a w σ e pz.1 pz.2) := by
  have hbe : ContDiff ℝ (⊤ : ℕ∞)
      (fun pz : (ℝ × Pos × Pos) × Phase => cp_be a w σ pz.1.1 e pz.2.1 pz.2.2) := by
    have hfun : (fun pz : (ℝ × Pos × Pos) × Phase => cp_be a w σ pz.1.1 e pz.2.1 pz.2.2)
        = fun pz => mx_be ((((a * w)⁻¹ • (pz.2.1 - (pz.1.1 - σ) • pz.2.2), w⁻¹ • pz.2.2))
            - mx_pt e) := rfl
    rw [hfun]
    exact mx_be_contDiff.comp (by fun_prop)
  have hin : ContDiff ℝ (⊤ : ℕ∞)
      (fun pz : (ℝ × Pos × Pos) × Phase =>
        inner ℝ (mx_G ε (pz.2.1 - pz.1.2.1)) (mx_J U (pz.2.2 - pz.1.2.2))) :=
    ContDiff.inner ℝ ((mx_G_contDiff hε).comp (by fun_prop))
      ((mx_J_contDiff hU).comp (by fun_prop))
  exact hbe.mul hin

lemma cp_Term_slice {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a w σ : ℝ) (e : cp_Lat)
    (q : ℝ × Pos × Pos) : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => cp_Term ε U a w σ e q z) := by
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => ((q, z) : (ℝ × Pos × Pos) × Phase)) := by
    fun_prop
  have h3 := (cp_Term_smooth hε hU a w σ e).comp h2
  exact h3

/-- The finite sum of `iteratedFDeriv` over a finset. -/
theorem cp_iter_sum {ι : Type*} (S : Finset ι) (f : ι → Phase → ℝ)
    (hf : ∀ j ∈ S, ContDiff ℝ (⊤ : ℕ∞) (f j)) (i : ℕ) (z : Phase) :
    iteratedFDeriv ℝ i (fun p => ∑ j ∈ S, f j p) z = ∑ j ∈ S, iteratedFDeriv ℝ i (f j) z := by
  have h : (fun p => ∑ j ∈ S, f j p) = ∑ j ∈ S, f j := by
    funext p
    simp [Finset.sum_apply]
  rw [h, iteratedFDeriv_sum_apply (fun j hj => (hf j hj).contDiffAt.of_le (by simp))]

/-- The index set of the slabs which contain `[a', b']`, for an interval free of jump times. -/
noncomputable def cp_Fab (M : Finset ℕ) (σ σ' : ℕ → ℝ) (a' b' : ℝ) : Finset ℕ :=
  M.filter (fun m => σ m ≤ a' ∧ b' ≤ σ' m)

lemma cp_g_eq_sum (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (p : Phase) :
    cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2
      = s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
          cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) p := by
  rfl

set_option maxHeartbeats 600000 in
/-- **Time regularity of `cp_g`** (clause `Work.Test`). Let `J` be a finite set of times containing
all `σ m, σ' m` (`m ∈ M`) and contained in `[0, tf]`, and let the sources be `C¹` on every closed
interval `[a', b']` with `(a', b')` free of `J`. Then `cp_g(u, ·)` is smooth for each `u`, and on
each such open interval the `i`-th `z`-derivatives of `cp_g` are `C¹` in `(u, z)`, for every `i`. -/
theorem cp_g_test (tf ε U w s : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (hS : cp_Slabs ε U w M σ σ' a) (J : Finset ℝ)
    (hJ : ∀ t ∈ J, t ∈ Icc 0 tf) (hσJ : ∀ m ∈ M, σ m ∈ J ∧ σ' m ∈ J)
    (hC1 : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ tf →
      Disjoint (Ioo a' b') (J : Set ℝ) → ContDiffOn ℝ 1 (X m e) (Icc a' b') ∧
        ContDiffOn ℝ 1 (V m e) (Icc a' b')) :
    Work.Test tf (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) J := by
  have hε : 0 < ε := hS.pos.1
  have hU0 : U ≠ 0 := hS.pos.2.2.2.ne'
  have hsm : ∀ (m : ℕ) (e : cp_Lat) (u : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) p) :=
    fun m e u => cp_Term_slice hε hU0 (a m) w (σ m) e _
  refine ⟨fun u => ?_, hJ, fun i _ a' b' ha hab hb hdisj => ?_⟩
  · have hfun : (fun p : Phase => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2)
        = fun p => s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
            cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) p := by
      funext p
      exact cp_g_eq_sum ε U s w M σ σ' a 𝒞 X V u p
    rw [hfun]
    exact contDiff_const.mul (ContDiff.sum fun m _ => ContDiff.sum fun e _ => hsm m e u)
  · have hnot := Set.disjoint_left.1 hdisj
    have hF : ∀ u ∈ Ioo a' b', M.filter (fun m => u ∈ Ico (σ m) (σ' m)) = cp_Fab M σ σ' a' b' := by
      intro u hu
      refine Finset.filter_congr fun m hm => ?_
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra hc
          push_neg at hc
          exact hnot ⟨hc, lt_of_le_of_lt h1 hu.2⟩ (Finset.mem_coe.2 (hσJ m hm).1)
        · by_contra hc
          push_neg at hc
          exact hnot ⟨lt_of_lt_of_le hu.1 h2.le, hc⟩ (Finset.mem_coe.2 (hσJ m hm).2)
      · rintro ⟨h1, h2⟩
        exact ⟨h1.trans hu.1.le, hu.2.trans_le h2⟩
    have hKc : ∀ m ∈ cp_Fab M σ σ' a' b', ∀ e ∈ 𝒞 m, ContDiffOn ℝ 1
        (fun q : ℝ × Phase => iteratedFDeriv ℝ i
          (fun z => cp_Term ε U (a m) w (σ m) e (q.1, X m e q.1, V m e q.1) z) q.2)
        (Icc a' b' ×ˢ univ) := by
      intro m hm e he
      have hmM : m ∈ M := (Finset.mem_filter.1 hm).1
      obtain ⟨hX, hV⟩ := hC1 m hmM e he a' b' ha hab hb hdisj
      have c1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => q.1) (Icc a' b' ×ˢ univ) :=
        contDiff_fst.contDiffOn
      have c2 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => X m e q.1) (Icc a' b' ×ˢ univ) :=
        hX.comp contDiff_fst.contDiffOn (fun q hq => hq.1)
      have c3 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => V m e q.1) (Icc a' b' ×ˢ univ) :=
        hV.comp contDiff_fst.contDiffOn (fun q hq => hq.1)
      have hcurve : ContDiffOn ℝ 1
          (fun q : ℝ × Phase => (((q.1, X m e q.1, V m e q.1) : ℝ × Pos × Pos), q.2))
          (Icc a' b' ×ˢ univ) :=
        (c1.prodMk (c2.prodMk c3)).prodMk contDiffOn_snd
      have hK := cp_iter_contDiff (fun (p : ℝ × Pos × Pos) (z : Phase) =>
        cp_Term ε U (a m) w (σ m) e p z) (cp_Term_smooth hε hU0 (a m) w (σ m) e) i
      have hK1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun pz : (ℝ × Pos × Pos) × Phase =>
          iteratedFDeriv ℝ i (fun z => cp_Term ε U (a m) w (σ m) e pz.1 z) pz.2) :=
        hK.of_le (by simp)
      have hcomp := hK1.comp_contDiffOn hcurve
      exact hcomp
    refine ⟨fun q => s ^ 2 • ∑ m ∈ cp_Fab M σ σ' a' b', ∑ e ∈ 𝒞 m,
        iteratedFDeriv ℝ i (fun z => cp_Term ε U (a m) w (σ m) e (q.1, X m e q.1, V m e q.1) z) q.2,
      ?_, ?_⟩
    · exact (ContDiffOn.sum fun m hm => ContDiffOn.sum fun e he => hKc m hm e he).const_smul (s ^ 2)
    · intro u hu z
      have hfun : (fun p : Phase => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2)
          = fun p => s ^ 2 • ∑ m ∈ cp_Fab M σ σ' a' b', ∑ e ∈ 𝒞 m,
              cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) p := by
        funext p
        rw [cp_g_eq_sum ε U s w M σ σ' a 𝒞 X V u p, hF u hu, smul_eq_mul]
      have hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => ∑ m ∈ cp_Fab M σ σ' a' b', ∑ e ∈ 𝒞 m,
          cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) p) :=
        ContDiff.sum fun m _ => ContDiff.sum fun e _ => hsm m e u
      show s ^ 2 • ∑ m ∈ cp_Fab M σ σ' a' b', ∑ e ∈ 𝒞 m,
          iteratedFDeriv ℝ i (fun z => cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) z) z
        = iteratedFDeriv ℝ i (fun p : Phase => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) z
      rw [hfun, iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le (by simp))]
      congr 1
      have h1 := cp_iter_sum (cp_Fab M σ σ' a' b')
        (fun m p => ∑ e ∈ 𝒞 m, cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) p)
        (fun m _ => ContDiff.sum fun e _ => hsm m e u) i z
      rw [h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact (cp_iter_sum (𝒞 m) (fun e p => cp_Term ε U (a m) w (σ m) e (u, X m e u, V m e u) p)
        (fun e _ => hsm m e u) i z).symm

end ChaosF.Proofs
