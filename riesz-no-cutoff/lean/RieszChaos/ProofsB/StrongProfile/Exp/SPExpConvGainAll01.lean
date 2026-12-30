module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetDiff

/-!
# The all-order convolution-gain theorem and its time-dependent form
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-! ## The all-order convolution jet theorem -/

lemma iteratedFDeriv_zero_apply_eq {j : ℕ} {f : Pos → (Pos [×j]→L[ℝ] ℝ)} (w : Fin 0 → Pos) :
    iteratedFDeriv ℝ 0 f = fun y => (continuousMultilinearCurryFin0 ℝ Pos (Pos [×j]→L[ℝ] ℝ)).symm (f y) := rfl

lemma convJet_zero_eq {α : ℝ} (hα : 1 < α) (hα2 : α < 2) {ρ : Pos → ℝ}
    (hρc : Continuous ρ) {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hρd : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    convJet α 0 (fun y => iteratedFDeriv ℝ 0 ρ y) =
      fun x => (continuousMultilinearCurryFin0 ℝ Pos Pos).symm (spConv α ρ x) := by
  funext x
  apply ContinuousMultilinearMap.ext
  intro w
  have hw : w = (0 : Fin 0 → Pos) := Subsingleton.elim _ _
  let Φ : Pos → (Pos [×0]→L[ℝ] ℝ) := fun y => iteratedFDeriv ℝ 0 ρ y
  have hΦc : Continuous Φ := by
    have h1 : Continuous (fun y : Pos => (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y)) :=
      (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm.continuous.comp hρc
    have h2 : Φ = fun y : Pos => (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y) := rfl
    rw [h2]
    exact h1
  have hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖)) := by
    intro y
    have h1 : ‖Φ y‖ = ‖ρ y‖ := by
      change ‖(continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y)‖ = ‖ρ y‖
      rw [LinearIsometryEquiv.norm_map]
    rw [h1]
    exact hρd y
  have hint := integrable_jetSmul_kernel hα hα2 hC0 hc hΦc hΦd x
  have hL : convJet α 0 Φ x w = spConv α ρ x := by
    unfold convJet spConv
    rw [ContinuousMultilinearMap.integral_apply hint w]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [jetSmul_apply]
      have hΦval : Φ y w = ρ y := by
        change iteratedFDeriv ℝ 0 ρ y w = ρ y
        have hLval : (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y) w = ρ y := by
          have hw0 : w = (0 : Fin 0 → Pos) := Subsingleton.elim _ _
          rw [hw0, ← continuousMultilinearCurryFin0_apply,
            LinearIsometryEquiv.apply_symm_apply]
        exact hLval
      rw [hΦval]
  have hval : (continuousMultilinearCurryFin0 ℝ Pos Pos).symm (spConv α ρ x) w =
      spConv α ρ x := by
    have hw0 : w = (0 : Fin 0 → Pos) := Subsingleton.elim _ _
    rw [hw0, ← continuousMultilinearCurryFin0_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hL, hval]

set_option maxHeartbeats 600000 in
theorem spConv_iteratedFDeriv {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    ∀ (m : ℕ) {ρ : Pos → ℝ}, ContDiff ℝ m ρ →
      (∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y : Pos,
        ‖iteratedFDeriv ℝ j ρ y‖ ≤ C * Real.exp (-(c * ‖y‖))) →
      (∀ j ≤ m, iteratedFDeriv ℝ j (spConv α ρ) =
        fun x : Pos => convJet α j (fun y => iteratedFDeriv ℝ j ρ y) x) ∧
      (∀ x : Pos, HasFDerivAt (convJet α m (fun y => iteratedFDeriv ℝ m ρ y))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
          (dConvJetML α m (fun y => iteratedFDeriv ℝ m ρ y) x)) x) := by
  intro m
  induction m with
  | zero =>
    intro ρ hρ hb
    have hρc : Continuous ρ := hρ.continuous
    obtain ⟨C, c, hC0, hc, hd⟩ := hb 0 le_rfl
    have hd' : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(c * ‖y‖)) := by
      intro y
      have := hd y
      simpa using this
    have hΦc : Continuous (fun y : Pos => iteratedFDeriv ℝ 0 ρ y) := by
      have h1 : Continuous (fun y : Pos => (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y)) :=
        (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm.continuous.comp hρc
      have h2 : (fun y : Pos => iteratedFDeriv ℝ 0 ρ y) =
          fun y : Pos => (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y) := rfl
      rw [h2]
      exact h1
    have hΦd : ∀ y : Pos, ‖iteratedFDeriv ℝ 0 ρ y‖ ≤ C * Real.exp (-(c * ‖y‖)) := by
      intro y
      have h1 : ‖iteratedFDeriv ℝ 0 ρ y‖ = ‖ρ y‖ := by
        change ‖(continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y)‖ = ‖ρ y‖
        rw [LinearIsometryEquiv.norm_map]
      rw [h1]
      exact hd' y
    refine ⟨fun j hj => ?_, fun x => ?_⟩
    · obtain rfl : j = 0 := by omega
      have h0 := (convJet_zero_eq hα hα2 hρc hC0 hc hd').symm
      rw [show iteratedFDeriv ℝ 0 (spConv α ρ) =
          (fun x : Pos => (continuousMultilinearCurryFin0 ℝ Pos Pos).symm
            (spConv α ρ x)) from rfl]
      exact h0
    · exact hasFDerivAt_convJet_kernel hα hα2 hC0 hc hΦc hΦd x
  | succ m ih =>
    intro ρ hρ hb
    have hρm : ContDiff ℝ m ρ := hρ.of_le (by exact_mod_cast Nat.le_succ m)
    have hbm : ∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y : Pos,
        ‖iteratedFDeriv ℝ j ρ y‖ ≤ C * Real.exp (-(c * ‖y‖)) :=
      fun j hj => hb j (le_trans hj (Nat.le_succ m))
    obtain ⟨hm_a, hm_deriv⟩ := ih hρm hbm
    let Φm : Pos → (Pos [×m]→L[ℝ] ℝ) := fun y => iteratedFDeriv ℝ m ρ y
    let Φs : Pos → (Pos [×(m + 1)]→L[ℝ] ℝ) := fun y => iteratedFDeriv ℝ (m + 1) ρ y
    have hΦm_c : Continuous Φm := by
      have hcont := (contDiff_nat_iff_continuous_differentiable.mp
        (hρm)).1 m le_rfl
      simpa [Φm] using hcont
    have hΦs_c : Continuous Φs := by
      have hcont := (contDiff_nat_iff_continuous_differentiable.mp
        hρ).1 (m + 1) le_rfl
      simpa [Φs] using hcont
    obtain ⟨Cm, cm, hCm0, hcm, hΦm_d⟩ := hb m (Nat.le_succ m)
    obtain ⟨Cs, cs, hCs0, hcs, hΦs_d⟩ := hb (m + 1) le_rfl
    have hdiff_Φm : Differentiable ℝ Φm := by
      have hd := (contDiff_nat_iff_continuous_differentiable.mp hρ).2 m (Nat.lt_succ_self m)
      simpa [Φm] using hd
    have hderiv_Φm : ∀ y : Pos, HasFDerivAt Φm
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) ℝ
          (Φs y)) y := by
      intro y
      have h1 : HasFDerivAt Φm (fderiv ℝ Φm y) y := (hdiff_Φm y).hasFDerivAt
      have hfd := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (E := Pos) (F := ℝ)
        (f := ρ) (n := m)) y
      have hfd' : fderiv ℝ Φm y =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) ℝ
            (Φs y) := by
        simpa [Φm, Φs, Function.comp_def] using hfd
      exact h1.congr_fderiv hfd'
    have hdiff_conv : ∀ x : Pos, HasFDerivAt (convJet α m Φm)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
          (convJet α (m + 1) Φs x)) x := by
      intro x
      exact hasFDerivAt_convJet_of_diff hα hα2 hCm0 hcm hCs0 hcs
        hΦm_c hΦm_d hΦs_c hΦs_d hderiv_Φm x
    have hEq_deriv : ∀ x : Pos,
        dConvJetML α m Φm x = convJet α (m + 1) Φs x := by
      intro x
      have h1 := hm_deriv x
      have h2 := hdiff_conv x
      have huniq := h1.unique h2
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => Pos) Pos).injective huniq
    refine ⟨fun j hj => ?_, fun x => ?_⟩
    · rcases Nat.lt_or_ge j (m + 1) with hjlt | hjge
      · have hjle : j ≤ m := Nat.lt_succ_iff.mp hjlt
        exact hm_a j hjle
      · have hjeq : j = m + 1 := le_antisymm hj hjge
        subst hjeq
        funext x
        have hfd_step : fderiv ℝ (iteratedFDeriv ℝ m (spConv α ρ)) x =
            continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
              (iteratedFDeriv ℝ (m + 1) (spConv α ρ) x) := by
          have h := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (E := Pos) (F := Pos)
            (f := spConv α ρ) (n := m)) x
          simpa [Function.comp_def] using h
        have hder1 : HasFDerivAt (iteratedFDeriv ℝ m (spConv α ρ))
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
              (dConvJetML α m Φm x)) x := by
          rw [hm_a m le_rfl]
          exact hm_deriv x
        have hder1' : HasFDerivAt (iteratedFDeriv ℝ m (spConv α ρ))
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
              (iteratedFDeriv ℝ (m + 1) (spConv α ρ) x)) x := by
          have hfd_diff : HasFDerivAt (iteratedFDeriv ℝ m (spConv α ρ))
              (fderiv ℝ (iteratedFDeriv ℝ m (spConv α ρ)) x) x :=
            hder1.differentiableAt.hasFDerivAt
          rwa [hfd_step] at hfd_diff
        have heq := hder1'.unique hder1
        have hiter : iteratedFDeriv ℝ (m + 1) (spConv α ρ) x =
            dConvJetML α m Φm x := by
          exact (continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (m + 1) => Pos) Pos).injective heq
        rw [hiter, hEq_deriv x]
    · exact hasFDerivAt_convJet_kernel hα hα2 hCs0 hcs hΦs_c hΦs_d x



/-- The all-order convolution-gain formula in the integral form
`D^j (spConv α ρ) x = ∫ y, (D^j ρ y).smulRight (K(x - y))`, together with the
top-order derivative candidate obtained by differentiating the kernel once. -/
theorem spConv_iteratedFDeriv_integral {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {m : ℕ} {ρ : Pos → ℝ} (hρ : ContDiff ℝ m ρ)
    (hdec : ∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y : Pos,
      ‖iteratedFDeriv ℝ j ρ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    (∀ j ≤ m, iteratedFDeriv ℝ j (spConv α ρ) =
      fun x : Pos => ∫ y : Pos,
        (iteratedFDeriv ℝ j ρ y).smulRight (rieszKernel α (x - y))) ∧
    (∀ x : Pos, HasFDerivAt
      (fun x' : Pos => ∫ y : Pos,
        (iteratedFDeriv ℝ m ρ y).smulRight (rieszKernel α (x' - y)))
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
        (dConvJetML α m (fun y : Pos => iteratedFDeriv ℝ m ρ y) x)) x) := by
  obtain ⟨ha, hb⟩ := spConv_iteratedFDeriv hα hα2 m hρ hdec
  refine ⟨fun j hj => ?_, fun x => ?_⟩
  · funext x
    have h := congrFun (ha j hj) x
    simpa [convJet, jetSmul_eq] using h
  · have h := hb x
    have hfun : convJet α m (fun y : Pos => iteratedFDeriv ℝ m ρ y) =
        fun x' : Pos => ∫ y : Pos,
          (iteratedFDeriv ℝ m ρ y).smulRight (rieszKernel α (x' - y)) := by
      funext x'
      unfold convJet
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => jetSmul_eq m _ _
    rw [hfun] at h
    exact h

lemma continuous_iteratedFDeriv_of_contDiff {m j : ℕ} {ρ : Pos → ℝ}
    (hρ : ContDiff ℝ m ρ) (hj : j ≤ m) :
    Continuous (fun y : Pos => iteratedFDeriv ℝ j ρ y) := by
  have hle : (j : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hj
  exact (contDiff_nat_iff_continuous_differentiable.mp (hρ.of_le hle)).1 j le_rfl

lemma differentiable_iteratedFDeriv_of_contDiff {m j : ℕ} {ρ : Pos → ℝ}
    (hρ : ContDiff ℝ m ρ) (hj : j < m) :
    Differentiable ℝ (fun y : Pos => iteratedFDeriv ℝ j ρ y) := by
  have hle : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast Nat.succ_le_of_lt hj
  have hcont := (contDiff_nat_iff_continuous_differentiable.mp (hρ.of_le hle)).2 j (Nat.lt_succ_self j)
  exact hcont

lemma hasFDerivAt_iteratedFDeriv_of_contDiff {m j : ℕ} {ρ : Pos → ℝ}
    (hρ : ContDiff ℝ m ρ) (hj : j < m) (y : Pos) :
    HasFDerivAt (fun y' : Pos => iteratedFDeriv ℝ j ρ y')
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (iteratedFDeriv ℝ (j + 1) ρ y)) y := by
  have hdiff := differentiable_iteratedFDeriv_of_contDiff hρ hj
  have h1 : HasFDerivAt (fun y' : Pos => iteratedFDeriv ℝ j ρ y')
      (fderiv ℝ (fun y' : Pos => iteratedFDeriv ℝ j ρ y') y) y :=
    (hdiff y).hasFDerivAt
  have hfd := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (E := Pos) (F := ℝ)
    (f := ρ) (n := j)) y
  have hfd' : fderiv ℝ (fun y' : Pos => iteratedFDeriv ℝ j ρ y') y =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (iteratedFDeriv ℝ (j + 1) ρ y) := by
    simpa [Function.comp_def] using hfd
  exact h1.congr_fderiv hfd'

set_option maxHeartbeats 600000 in
theorem spConv_iteratedFDeriv_succ {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {m : ℕ} {ρ : Pos → ℝ} (hρ : ContDiff ℝ m ρ)
    (hdec : ∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y : Pos,
      ‖iteratedFDeriv ℝ j ρ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    iteratedFDeriv ℝ (m + 1) (spConv α ρ) =
      fun x : Pos => dConvJetML α m (fun y => iteratedFDeriv ℝ m ρ y) x := by
  obtain ⟨hm_a, hm_deriv⟩ := spConv_iteratedFDeriv hα hα2 m hρ hdec
  funext x
  have h1 : HasFDerivAt (iteratedFDeriv ℝ m (spConv α ρ))
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
        (dConvJetML α m (fun y => iteratedFDeriv ℝ m ρ y) x)) x := by
    rw [hm_a m le_rfl]
    exact hm_deriv x
  have hfd : fderiv ℝ (iteratedFDeriv ℝ m (spConv α ρ)) x =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
        (iteratedFDeriv ℝ (m + 1) (spConv α ρ) x) := by
    have h := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (E := Pos) (F := Pos)
      (f := spConv α ρ) (n := m)) x
    simpa [Function.comp_def] using h
  have hfd2 : fderiv ℝ (iteratedFDeriv ℝ m (spConv α ρ)) x =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos
        (dConvJetML α m (fun y => iteratedFDeriv ℝ m ρ y) x) := h1.fderiv
  have heq := hfd.symm.trans hfd2
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Pos) Pos).injective heq

set_option maxHeartbeats 600000 in
theorem spConv_contDiff_of_jets {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {m : ℕ} {ρ : Pos → ℝ} (hρ : ContDiff ℝ m ρ)
    (hdec : ∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y : Pos,
      ‖iteratedFDeriv ℝ j ρ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    ContDiff ℝ (m + 1) (spConv α ρ) := by
  obtain ⟨hm_a, hm_deriv⟩ := spConv_iteratedFDeriv hα hα2 m hρ hdec
  have hsucc := spConv_iteratedFDeriv_succ hα hα2 hρ hdec
  -- continuity and differentiability of all derivatives
  have hcont_all : ∀ j ≤ m + 1,
      Continuous (fun x : Pos => iteratedFDeriv ℝ j (spConv α ρ) x) := by
    intro j hj
    rcases Nat.lt_or_ge j (m + 1) with hjlt | hjge
    · have hjle : j ≤ m := Nat.lt_succ_iff.mp hjlt
      obtain ⟨C, c, hC0, hc, hd⟩ := hdec j hjle
      have hΦc := continuous_iteratedFDeriv_of_contDiff hρ hjle
      have hcont := continuous_convJet (α := α) (j := j) hα hα2 hC0 hc hΦc hd
      have hEq := hm_a j hjle
      have hfun : (fun x : Pos => iteratedFDeriv ℝ j (spConv α ρ) x) =
          fun x => convJet α j (fun y => iteratedFDeriv ℝ j ρ y) x := by
        funext x
        exact congrFun hEq x
      rw [hfun]
      exact hcont
    · have hjeq : j = m + 1 := le_antisymm hj hjge
      subst hjeq
      obtain ⟨C, c, hC0, hc, hd⟩ := hdec m le_rfl
      have hΦc := continuous_iteratedFDeriv_of_contDiff hρ (le_refl m)
      have hcontD := continuous_dConvJetML (α := α) (C := C) (c := c) (j := m)
        (Φ := fun y => iteratedFDeriv ℝ m ρ y) hα hα2 hC0 hc hΦc hd
      have hfun : (fun x : Pos => iteratedFDeriv ℝ (m + 1) (spConv α ρ) x) =
          fun x => dConvJetML α m (fun y => iteratedFDeriv ℝ m ρ y) x := by
        funext x
        exact congrFun hsucc x
      rw [hfun]
      exact hcontD
  have hdiff_all : ∀ j < m + 1,
      Differentiable ℝ (fun x : Pos => iteratedFDeriv ℝ j (spConv α ρ) x) := by
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp hj
    rcases Nat.lt_or_ge j m with hjlt | hjge
    · obtain ⟨Cj, cj, hCj0, hcj, hdj⟩ := hdec j hjle
      obtain ⟨Cq, cq, hCq0, hcq, hdq⟩ := hdec (j + 1) (Nat.succ_le_of_lt hjlt)
      have hΦc := continuous_iteratedFDeriv_of_contDiff hρ hjle
      have hΦ'c := continuous_iteratedFDeriv_of_contDiff (j := j + 1) hρ
        (Nat.succ_le_of_lt hjlt)
      have hderiv := fun y => hasFDerivAt_iteratedFDeriv_of_contDiff hρ hjlt y
      have hfd := hasFDerivAt_convJet_of_diff (α := α) hα hα2 hCj0 hcj hCq0 hcq
        hΦc hdj hΦ'c hdq hderiv
      have hEq := hm_a j hjle
      have hdiff_conv : Differentiable ℝ (convJet α j (fun y => iteratedFDeriv ℝ j ρ y)) :=
        fun x => (hfd x).differentiableAt
      rw [hEq]
      exact hdiff_conv
    · have hjeq : j = m := le_antisymm hjle hjge
      have hEq := hm_a j hjle
      rw [hEq, hjeq]
      exact fun x => (hm_deriv x).differentiableAt
  exact contDiff_nat_iff_continuous_differentiable.mpr ⟨hcont_all, hdiff_all⟩




end RieszChaos.I1
