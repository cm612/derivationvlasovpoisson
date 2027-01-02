module

public import VPFPChaos.Tracking.H2.Close.AsmFiber
public import VPFPChaos.Tracking.H2.Close.AsmDefs
public import VPFPChaos.Infra.Dynkin.GenK

/-!
# H2 closing, joint continuity of the generator of the weighted test

For a function `Ψ : ℝ × X → ℝ` of class `C²` on `Icc 0 t ×ˢ univ`, the first and second
fibre derivatives in `X` are expressed through `fderivWithin` of `Ψ` on the slab, and are jointly
continuous there. This gives the joint continuity of `genK` of the weighted test in
`(time, configuration, drift)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface VPFPChaos.Dynkin

section Parametric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The slab `Icc 0 t ×ˢ univ` has unique differentiability for `0 < t`. -/
lemma trkH2g_uniqueDiff {t : ℝ} (ht : 0 < t) :
    UniqueDiffOn ℝ (Icc (0 : ℝ) t ×ˢ (univ : Set X)) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc ht) uniqueDiffOn_univ

/-- The embedding `w ↦ (s, w)` has derivative `inr`. -/
lemma trkH2g_embed {s : ℝ} (w : X) :
    HasFDerivAt (fun w' : X => ((s, w') : ℝ × X)) (ContinuousLinearMap.inr ℝ ℝ X) w := by
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) (E := X) s w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)
  have hL : ContinuousLinearMap.inr ℝ ℝ X
      = ContinuousLinearMap.prod (0 : X →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ X) := by
    ext x <;> simp
  rw [hL]
  exact h2

/-- The fibre derivative of `Ψ (s, ·)` is the slab derivative restricted to the fibre. -/
lemma trkH2g_fiber_hasFDerivAt {Ψ : ℝ × X → ℝ} {t : ℝ} (ht : 0 < t)
    (hΨ : ContDiffOn ℝ 2 Ψ (Icc (0 : ℝ) t ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (w : X) :
    HasFDerivAt (fun w' : X => Ψ (s, w'))
      ((fderivWithin ℝ Ψ (Icc (0 : ℝ) t ×ˢ univ) (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ X)) w := by
  have hmem : (s, w) ∈ Icc (0 : ℝ) t ×ˢ (univ : Set X) := ⟨hs, mem_univ _⟩
  have hFd : DifferentiableWithinAt ℝ Ψ (Icc (0 : ℝ) t ×ˢ univ) (s, w) :=
    (hΨ.differentiableOn (by norm_num)) _ hmem
  exact trkH2f_hasFDerivAt_comp (E := X) (V := ℝ × X) (G := ℝ) hFd
    ((trkH2g_uniqueDiff ht) _ hmem) (fun w' => ⟨hs, mem_univ _⟩) (trkH2g_embed (s := s) w)

/-- Fibre derivative as a function of the configuration. -/
lemma trkH2g_fderiv_fiber {Ψ : ℝ × X → ℝ} {t : ℝ} (ht : 0 < t)
    (hΨ : ContDiffOn ℝ 2 Ψ (Icc (0 : ℝ) t ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (w : X) :
    fderiv ℝ (fun w' : X => Ψ (s, w')) w
      = (fderivWithin ℝ Ψ (Icc (0 : ℝ) t ×ˢ univ) (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
  (trkH2g_fiber_hasFDerivAt ht hΨ hs w).fderiv

/-- Second fibre derivative along constant directions, through the slab derivative. -/
lemma trkH2g_hess {Ψ : ℝ × X → ℝ} {t : ℝ} (ht : 0 < t)
    (hΨ : ContDiffOn ℝ 2 Ψ (Icc (0 : ℝ) t ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    (z v w : X) :
    fderiv ℝ (fun w' : X => fderiv ℝ (fun w'' : X => Ψ (s, w'')) w') z v w
      = fderivWithin ℝ (fderivWithin ℝ Ψ (Icc (0 : ℝ) t ×ˢ univ)) (Icc (0 : ℝ) t ×ˢ univ) (s, z)
          (ContinuousLinearMap.inr ℝ ℝ X v) (ContinuousLinearMap.inr ℝ ℝ X w) := by
  set S : Set (ℝ × X) := Icc (0 : ℝ) t ×ˢ univ with hSdef
  have hV : ContDiffOn ℝ 1 (fderivWithin ℝ Ψ S) S :=
    hΨ.fderivWithin (trkH2g_uniqueDiff ht) (by norm_num)
  have hfun : (fun w' : X => fderiv ℝ (fun w'' : X => Ψ (s, w'')) w')
      = fun w' : X => (fderivWithin ℝ Ψ S (s, w')).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
    funext fun w' => trkH2g_fderiv_fiber ht hΨ hs w'
  have hmem : (s, z) ∈ S := ⟨hs, mem_univ _⟩
  have hVd : HasFDerivAt (fun w' : X => fderivWithin ℝ Ψ S (s, w'))
      ((fderivWithin ℝ (fderivWithin ℝ Ψ S) S (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ X)) z :=
    trkH2f_hasFDerivAt_comp (E := X) (V := ℝ × X) (G := (ℝ × X →L[ℝ] ℝ))
      ((hV.differentiableOn (by norm_num)) _ hmem) ((trkH2g_uniqueDiff ht) _ hmem)
      (fun w' => ⟨hs, mem_univ _⟩) (trkH2g_embed (s := s) z)
  let Φ : (ℝ × X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ X (ℝ × X) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ X)
  have hΦ := Φ.hasFDerivAt.comp z hVd
  have hfd : fderiv ℝ (fun w' : X => (fderivWithin ℝ Ψ S (s, w')).comp
      (ContinuousLinearMap.inr ℝ ℝ X)) z
      = Φ.comp ((fderivWithin ℝ (fderivWithin ℝ Ψ S) S (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ X)) :=
    hΦ.fderiv
  rw [hfun, hfd]
  rfl

/-- Joint continuity of the slab derivative on the slab. -/
lemma trkH2g_D_continuousOn {Ψ : ℝ × X → ℝ} {t : ℝ} (ht : 0 < t)
    (hΨ : ContDiffOn ℝ 2 Ψ (Icc (0 : ℝ) t ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X => fderivWithin ℝ Ψ (Icc (0 : ℝ) t ×ˢ univ) q)
      (Icc (0 : ℝ) t ×ˢ univ) :=
  hΨ.continuousOn_fderivWithin (trkH2g_uniqueDiff ht) (by norm_num)

/-- Joint continuity of the second slab derivative on the slab. -/
lemma trkH2g_D2_continuousOn {Ψ : ℝ × X → ℝ} {t : ℝ} (ht : 0 < t)
    (hΨ : ContDiffOn ℝ 2 Ψ (Icc (0 : ℝ) t ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X => fderivWithin ℝ (fderivWithin ℝ Ψ (Icc (0 : ℝ) t ×ˢ univ))
        (Icc (0 : ℝ) t ×ˢ univ) q) (Icc (0 : ℝ) t ×ˢ univ) := by
  have hV : ContDiffOn ℝ 1 (fderivWithin ℝ Ψ (Icc (0 : ℝ) t ×ˢ univ)) (Icc (0 : ℝ) t ×ˢ univ) :=
    hΨ.fderivWithin (trkH2g_uniqueDiff ht) (by norm_num)
  exact hV.continuousOn_fderivWithin (trkH2g_uniqueDiff ht) (by norm_num)

end Parametric

section Weighted

/-- The weighted test as a function of `(time, configuration)`. -/
noncomputable def trkH2g_Psi {n k : ℕ} (hk : k ≤ n) (ψ : (Fin k → Phase) → ℝ)
    (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ) (t α : ℝ) : ℝ × (Fin n → Phase) → ℝ :=
  fun q => trkH2_weightedTest (n := n) hk ψ u mfun t α q.1 q.2

/-- The weighted test is `C²` jointly on the closed slab. -/
lemma trkH2g_Psi_contDiffOn {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {ν t : ℝ} {E : ℝ → Pos → Pos}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (mfun : ℝ → ℝ) (α : ℝ) :
    ContDiffOn ℝ 2 (trkH2g_Psi (n := n) hk ψ u mfun t α) (Icc (0 : ℝ) t ×ˢ univ) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hsub : ContDiff ℝ 2 (fun q : ℝ × (Fin n → Phase) => trkH2_sub hk q.2) := by
    unfold trkH2_sub
    fun_prop
  have hpsi : ContDiffOn ℝ 2 (fun q : ℝ × (Fin n → Phase) => ψ (trkH2_sub hk q.2))
      (Icc (0 : ℝ) t ×ˢ univ) :=
    (hψ2.comp hsub).contDiffOn
  have hu : ∀ j : Fin n, ContDiffOn ℝ 2
      (fun q : ℝ × (Fin n → Phase) => u q.1 (q.2 j)) (Icc (0 : ℝ) t ×ˢ univ) := by
    intro j
    have hmap : ContDiff ℝ 2 (fun q : ℝ × (Fin n → Phase) => ((q.1, q.2 j) : ℝ × Phase)) := by
      fun_prop
    exact hB.contDiffOn.comp hmap.contDiffOn (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hext : ContDiffOn ℝ 2
      (fun q : ℝ × (Fin n → Phase) => trkH2_extPhi (n := n) k u mfun t q.1 q.2)
      (Icc (0 : ℝ) t ×ˢ univ) := by
    unfold trkH2_extPhi
    refine ContDiffOn.sum fun j _ => ?_
    by_cases h : k ≤ (j : ℕ)
    · simp only [if_pos h]
      exact (hu j).sub contDiffOn_const
    · simp only [if_neg h]
      exact contDiffOn_const
  unfold trkH2g_Psi trkH2_weightedTest trkH2_psiPre
  exact hpsi.mul (ContDiffOn.exp (contDiffOn_const.mul hext))

/-- For a fixed time, the weighted test is `C²` in the configuration. -/
lemma trkH2g_wt_contDiff_fixed {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {u : ℝ → Phase → ℝ} (mfun : ℝ → ℝ) (t α s : ℝ)
    (hus : ContDiff ℝ 2 (fun q : Phase => u s q)) :
    ContDiff ℝ 2 (fun w : Fin n → Phase => trkH2_weightedTest (n := n) hk ψ u mfun t α s w) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hsub : ContDiff ℝ 2 (fun w : Fin n → Phase => trkH2_sub hk w) := by
    unfold trkH2_sub
    fun_prop
  have hu : ∀ j : Fin n, ContDiff ℝ 2 (fun w : Fin n → Phase => u s (w j)) :=
    fun j => hus.comp (f := fun w : Fin n → Phase => w j) (by fun_prop)
  have hext : ContDiff ℝ 2 (fun w : Fin n → Phase => trkH2_extPhi (n := n) k u mfun t s w) := by
    unfold trkH2_extPhi
    refine ContDiff.sum fun j _ => ?_
    by_cases h : k ≤ (j : ℕ)
    · simp only [if_pos h]
      exact (hu j).sub contDiff_const
    · simp only [if_neg h]
      exact contDiff_const
  unfold trkH2_weightedTest trkH2_psiPre
  exact (hψ2.comp hsub).mul (Real.contDiff_exp.comp (contDiff_const.mul hext))

/-- The configuration derivative of the weighted test at a fixed time, through the slab. -/
lemma trkH2g_key1 {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {ν t : ℝ} {E : ℝ → Pos → Pos}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (mfun : ℝ → ℝ) (α : ℝ) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (z : Fin n → Phase)
    (v : Fin n → Phase) :
    fderiv ℝ (trkH2_weightedTest (n := n) hk ψ u mfun t α s) z v
      = fderivWithin ℝ (trkH2g_Psi (n := n) hk ψ u mfun t α) (Icc (0 : ℝ) t ×ˢ univ) (s, z)
          (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase) v) := by
  have hΨ := trkH2g_Psi_contDiffOn hk hψ hB mfun α
  have h := trkH2g_fderiv_fiber ht hΨ hs z
  have e : trkH2_weightedTest (n := n) hk ψ u mfun t α s
      = fun w' : Fin n → Phase => trkH2g_Psi (n := n) hk ψ u mfun t α (s, w') := rfl
  rw [e, h]
  rfl

/-- The configuration second derivative of the weighted test, through the slab. -/
lemma trkH2g_key2 {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {ν t : ℝ} {E : ℝ → Pos → Pos}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (mfun : ℝ → ℝ) (α : ℝ) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (z v w : Fin n → Phase) :
    fderiv ℝ (fderiv ℝ (trkH2_weightedTest (n := n) hk ψ u mfun t α s)) z v w
      = fderivWithin ℝ (fderivWithin ℝ (trkH2g_Psi (n := n) hk ψ u mfun t α)
          (Icc (0 : ℝ) t ×ˢ univ)) (Icc (0 : ℝ) t ×ˢ univ) (s, z)
          (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase) v)
          (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase) w) := by
  have hΨ := trkH2g_Psi_contDiffOn hk hψ hB mfun α
  have e : trkH2_weightedTest (n := n) hk ψ u mfun t α s
      = fun w' : Fin n → Phase => trkH2g_Psi (n := n) hk ψ u mfun t α (s, w') := rfl
  rw [e]
  exact trkH2g_hess ht hΨ hs z v w

/-- Closed formula of the generator of the weighted test at a fixed time. -/
lemma trkH2g_genK_formula {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {ν t : ℝ} {E : ℝ → Pos → Pos}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (mfun : ℝ → ℝ) (α : ℝ) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    (hus : ContDiff ℝ 2 (fun q : Phase => u s q)) (z : Fin n → Phase) (β : Fin n → Pos) :
    genK ν (trkH2_weightedTest (n := n) hk ψ u mfun t α s) z β
      = (∑ i : Fin n,
          ((fderivWithin ℝ (trkH2g_Psi (n := n) hk ψ u mfun t α) (Icc (0 : ℝ) t ×ˢ univ) (s, z))
              (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
                (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (z i).2)))
            + (fderivWithin ℝ (trkH2g_Psi (n := n) hk ψ u mfun t α) (Icc (0 : ℝ) t ×ˢ univ) (s, z))
              (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
                (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (β i))))))
        + ν * ∑ i : Fin n, ∑ a : Fin 3,
          (fderivWithin ℝ (fderivWithin ℝ (trkH2g_Psi (n := n) hk ψ u mfun t α)
            (Icc (0 : ℝ) t ×ˢ univ)) (Icc (0 : ℝ) t ×ˢ univ) (s, z))
            (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
              (liftPV 0 (Pi.single i (EuclideanSpace.single a 1))))
            (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
              (liftPV 0 (Pi.single i (EuclideanSpace.single a 1)))) := by
  rw [genK_eq_closed (trkH2g_wt_contDiff_fixed hk hψ mfun t α s hus) ν z β]
  have hiter : ∀ c : Fin n → Phase,
      iteratedFDeriv ℝ 2 (trkH2_weightedTest (n := n) hk ψ u mfun t α s) z ![c, c]
        = fderiv ℝ (fderiv ℝ (trkH2_weightedTest (n := n) hk ψ u mfun t α s)) z c c := by
    intro c
    rw [iteratedFDeriv_two_apply]
    rfl
  simp only [trkH2g_key1 hk hψ hB mfun α ht hs, hiter, trkH2g_key2 hk hψ hB mfun α ht hs]

end Weighted

section Main

/-- Asm3: joint continuity of the generator of the weighted test in `(time, configuration,
drift)` on the closed slab. Assumes `0 < t`. -/
theorem trkH2a_genK_cont {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ν t : ℝ} {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (mfun : ℝ → ℝ) (α : ℝ) :
    ContinuousOn (fun p : ℝ × (Fin n → Phase) × (Fin n → Pos) =>
        genK ν (trkH2_weightedTest (n := n) hk ψ u mfun t α p.1) p.2.1 p.2.2)
      (Icc (0 : ℝ) t ×ˢ univ ×ˢ univ) := by
  obtain ⟨K, hK⟩ := hB.phase_reg
  have hΨ := trkH2g_Psi_contDiffOn hk hψ hB mfun α
  have hmap : ContinuousOn (fun p : ℝ × (Fin n → Phase) × (Fin n → Pos) => (p.1, p.2.1))
      (Icc (0 : ℝ) t ×ˢ univ ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hmapS : MapsTo (fun p : ℝ × (Fin n → Phase) × (Fin n → Pos) => (p.1, p.2.1))
      (Icc (0 : ℝ) t ×ˢ univ ×ˢ univ) (Icc (0 : ℝ) t ×ˢ univ) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  have hD := (trkH2g_D_continuousOn ht hΨ).comp hmap hmapS
  have hE2 := (trkH2g_D2_continuousOn ht hΨ).comp hmap hmapS
  have hargL : ∀ i : Fin n, Continuous (fun p : ℝ × (Fin n → Phase) × (Fin n → Pos) =>
      ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
        (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (p.2.1 i).2))) := by
    intro i
    fun_prop
  have hargR : ∀ i : Fin n, Continuous (fun p : ℝ × (Fin n → Phase) × (Fin n → Pos) =>
      ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
        (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (p.2.2 i)))) := by
    intro i
    fun_prop
  have hGc : ContinuousOn (fun p : ℝ × (Fin n → Phase) × (Fin n → Pos) =>
      (∑ i : Fin n,
          ((fderivWithin ℝ (trkH2g_Psi (n := n) hk ψ u mfun t α) (Icc (0 : ℝ) t ×ˢ univ) (p.1, p.2.1))
              (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
                (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (p.2.1 i).2)))
            + (fderivWithin ℝ (trkH2g_Psi (n := n) hk ψ u mfun t α) (Icc (0 : ℝ) t ×ˢ univ)
                (p.1, p.2.1))
              (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
                (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (p.2.2 i))))))
        + ν * ∑ i : Fin n, ∑ a : Fin 3,
          (fderivWithin ℝ (fderivWithin ℝ (trkH2g_Psi (n := n) hk ψ u mfun t α)
            (Icc (0 : ℝ) t ×ˢ univ)) (Icc (0 : ℝ) t ×ˢ univ) (p.1, p.2.1))
            (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
              (liftPV 0 (Pi.single i (EuclideanSpace.single a 1))))
            (ContinuousLinearMap.inr ℝ ℝ (Fin n → Phase)
              (liftPV 0 (Pi.single i (EuclideanSpace.single a 1))))) (Icc (0 : ℝ) t ×ˢ univ ×ˢ univ) := by
    refine ContinuousOn.add (continuousOn_finsetSum _ fun i _ => ?_)
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun a _ => ?_))
    · exact ContinuousOn.add (hD.clm_apply (hargL i).continuousOn)
        (hD.clm_apply (hargR i).continuousOn)
    · exact (hE2.clm_apply continuousOn_const).clm_apply continuousOn_const
  refine hGc.congr fun p hp => ?_
  have hus : ContDiff ℝ 2 (fun q : Phase => u p.1 q) :=
    ((hK p.1 hp.1).1).of_le (by norm_num)
  exact trkH2g_genK_formula hk hψ hB mfun α ht hp.1 hus p.2.1 p.2.2

end Main

end VPFPChaos.Tracking.H2.Close
