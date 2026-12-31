module

public import RieszChaos.ProofsB.SignCore.Sgq7A

/-! # Q7. Successive integrations by parts on the support of the amplitude -/

set_option linter.unusedSectionVars false

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Coordinates of a linear form on the coordinate space. -/
theorem sgq7_lin_decomp (L : (ι × κ → ℝ) →L[ℝ] ℝ) (w : ι × κ → ℝ) :
    L w = ∑ j, w j * L (Pi.single j 1) := by
  have hw : w = ∑ j, w j • (Pi.single j (1 : ℝ) : ι × κ → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc L w = L (∑ j, w j • (Pi.single j (1 : ℝ) : ι × κ → ℝ)) := congrArg L hw
    _ = ∑ j, w j * L (Pi.single j 1) := by
        rw [map_sum]
        simp [map_smul, smul_eq_mul]

/-- The chain rule (i): `∑_c (A x)⁻¹ c e ∂_c (G ∘ Y) x = ∂_e G (Y x)` on `U`. -/
theorem sgq7_chain {U : Set (ι × κ → ℝ)} (hU : IsOpen U)
    {Y : (ι × κ → ℝ) → (ι × κ → ℝ)} (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U)
    {A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hA : ∀ x ∈ U, ∀ i j, A x i j = sgqPd j (fun y => Y y i) x)
    (hdet : ∀ x ∈ U, IsUnit (A x).det) {g : (ι × κ → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (e : ι × κ) {x : ι × κ → ℝ} (hx : x ∈ U) :
    sgqPd e g (Y x) = ∑ c, (A x)⁻¹ c e * sgqPd c (fun y => g (Y y)) x := by
  have hYd : DifferentiableAt ℝ Y x := (hY.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hx)
  have hgd : DifferentiableAt ℝ g (Y x) := (hg.differentiable (by simp)) _
  have hYc : ∀ c j, fderiv ℝ Y x (Pi.single c 1) j = A x j c := by
    intro c j
    have hcomp : fderiv ℝ Y x = ContinuousLinearMap.pi fun j' => fderiv ℝ (fun y => Y y j') x := by
      have hd : ∀ j' : ι × κ, DifferentiableAt ℝ (fun y => Y y j') x := fun j' =>
        (differentiableAt_pi.1 hYd) j'
      exact fderiv_pi hd
    rw [hcomp, hA x hx j c]
    simp [sgqPd]
  have hpd : ∀ c, sgqPd c (fun y => g (Y y)) x = ∑ j, A x j c * sgqPd j g (Y x) := by
    intro c
    show fderiv ℝ (fun y => g (Y y)) x (Pi.single c 1) = _
    rw [show (fun y => g (Y y)) = g ∘ Y from rfl, fderiv_comp x hgd hYd,
      ContinuousLinearMap.comp_apply, sgq7_lin_decomp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hYc c j]
    rfl
  have hmat : ∀ j, ∑ c, A x j c * (A x)⁻¹ c e = if j = e then 1 else 0 := by
    intro j
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv (A x) (hdet x hx)) j) e
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [h]
  calc sgqPd e g (Y x) = ∑ j, (if j = e then (1 : ℝ) else 0) * sgqPd j g (Y x) := by simp
    _ = ∑ j, (∑ c, A x j c * (A x)⁻¹ c e) * sgqPd j g (Y x) := by simp_rw [hmat]
    _ = ∑ j, ∑ c, (A x)⁻¹ c e * (A x j c * sgqPd j g (Y x)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c, ∑ j, (A x)⁻¹ c e * (A x j c * sgqPd j g (Y x)) := Finset.sum_comm
    _ = ∑ c, (A x)⁻¹ c e * sgqPd c (fun y => g (Y y)) x := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hpd c, Finset.mul_sum]

/-- The entries of `A` are smooth on `U`. -/
theorem sgq7_A_smooth {U : Set (ι × κ → ℝ)} (hU : IsOpen U)
    {Y : (ι × κ → ℝ) → (ι × κ → ℝ)} (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U)
    {A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hA : ∀ x ∈ U, ∀ i j, A x i j = sgqPd j (fun y => Y y i) x) :
    ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x i j) U := fun i j =>
  (sgq7_pd_contDiffOn hU (contDiffOn_pi.1 hY i) j).congr (fun x hx => hA x hx i j)

/-- The adjoint keeps the smoothness and the support. -/
theorem sgq7_adj {U : Set (ι × κ → ℝ)} (hU : IsOpen U)
    {Y : (ι × κ → ℝ) → (ι × κ → ℝ)} (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U)
    {A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hA : ∀ x ∈ U, ∀ i j, A x i j = sgqPd j (fun y => Y y i) x)
    (hdet : ∀ x ∈ U, IsUnit (A x).det) {l : (ι × κ → ℝ) → ℝ}
    (hl : ContDiffOn ℝ (⊤ : ℕ∞) l U) (e : ι × κ) {φ : (ι × κ → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sgqAdj A l e φ) U ∧ HasCompactSupport (sgqAdj A l e φ) ∧
      tsupport (sgqAdj A l e φ) ⊆ tsupport φ := by
  have hAsm := sgq7_A_smooth hU hY hA
  have hdet' : ∀ x ∈ U, (A x).det ≠ 0 := fun x hx => (hdet x hx).ne_zero
  have hInv : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (A x)⁻¹ c e) U := fun c =>
    sgq7_inv_contDiffOn hAsm hdet' c e
  have hB : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (A y)⁻¹ c e * φ y) U := fun c =>
    (hInv c).mul hφ
  have hz : ∀ x ∉ tsupport φ, sgqAdj A l e φ x = 0 := by
    intro x hx
    have hφ0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have hBz : ∀ c, sgqPd c (fun y => (A y)⁻¹ c e * φ y) x = 0 := fun c =>
      sgq7_pd_of_ev_zero c (Filter.Eventually.mono hφ0 (fun y hy => by simp [hy]))
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [sgqAdj, hBz, hφx]
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (sgqAdj A l e φ) U := by
    show ContDiffOn ℝ (⊤ : ℕ∞) (fun x => -(∑ c, sgqPd c (fun y => (A y)⁻¹ c e * φ y) x)
      - φ x * ∑ c, (A x)⁻¹ c e * sgqPd c l x) U
    refine ContDiffOn.sub (ContDiffOn.neg (ContDiffOn.sum fun c _ =>
      sgq7_pd_contDiffOn hU (hB c) c)) (hφ.mul (ContDiffOn.sum fun c _ =>
      (hInv c).mul (sgq7_pd_contDiffOn hU hl c)))
  have hcs : HasCompactSupport (sgqAdj A l e φ) := sgq7_cs hc hz
  exact ⟨hsm, hcs, sgq7_tsupport_sub (isClosed_tsupport φ) hz⟩

/-- Product rule for the directional derivative. -/
theorem sgq7_pd_mul {c d : (ι × κ → ℝ) → ℝ} {x : ι × κ → ℝ} (k : ι × κ)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) :
    sgqPd k (fun y => c y * d y) x = c x * sgqPd k d x + d x * sgqPd k c x := by
  show fderiv ℝ (fun y => c y * d y) x (Pi.single k 1) = _
  rw [show (fun y => c y * d y) = c * d from rfl, fderiv_mul hc hd]
  rfl

/-- One integration by parts: the adjoint of the field `∑ c, (A⁻¹) c e ∂_c`. -/
theorem sgq7_step {U : Set (ι × κ → ℝ)} (hU : IsOpen U)
    {Y : (ι × κ → ℝ) → (ι × κ → ℝ)} (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U)
    {A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hA : ∀ x ∈ U, ∀ i j, A x i j = sgqPd j (fun y => Y y i) x)
    (hdet : ∀ x ∈ U, IsUnit (A x).det) {l : (ι × κ → ℝ) → ℝ}
    (hl : ContDiffOn ℝ (⊤ : ℕ∞) l U) (e : ι × κ) {g : (ι × κ → ℝ) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {φ : (ι × κ → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ∫ x, sgqPd e g (Y x) * φ x * Real.exp (l x)
      = ∫ x, g (Y x) * sgqAdj A l e φ x * Real.exp (l x) := by
  have hT : IsClosed (tsupport φ) := isClosed_tsupport φ
  have hAsm := sgq7_A_smooth hU hY hA
  have hdet' : ∀ x ∈ U, (A x).det ≠ 0 := fun x hx => (hdet x hx).ne_zero
  have hInv : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (A x)⁻¹ c e) U := fun c =>
    sgq7_inv_contDiffOn hAsm hdet' c e
  have hGy : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g (Y x)) U := hg.comp_contDiffOn hY
  have hEc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Real.exp (l y)) U :=
    Real.contDiff_exp.comp_contDiffOn hl
  set ψ : ι × κ → (ι × κ → ℝ) → ℝ := fun c x => (A x)⁻¹ c e * φ x * Real.exp (l x) with hψdef
  have hψ : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞) (ψ c) U := fun c => ((hInv c).mul hφ).mul hEc
  have hψz : ∀ c x, x ∉ tsupport φ → ψ c x = 0 := fun c x hx => by
    simp [hψdef, image_eq_zero_of_notMem_tsupport hx]
  have hψev : ∀ c x, x ∉ tsupport φ → ψ c =ᶠ[𝓝 x] 0 := fun c x hx => by
    have hφ0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    exact Filter.Eventually.mono hφ0 (fun y hy => by simp [hψdef, hy])
  have hψsub : ∀ c, tsupport (ψ c) ⊆ tsupport φ := fun c =>
    sgq7_tsupport_sub hT (fun x hx => hψz c x hx)
  have hψglob : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (ψ c) := fun c =>
    sgq7_ext hU (hψ c) ((hψsub c).trans hs)
  have hψc : ∀ c, HasCompactSupport (ψ c) := fun c => sgq7_cs hc (fun x hx => hψz c x hx)
  -- the pointwise identity for the left integrand
  have hL : ∀ x, sgqPd e g (Y x) * φ x * Real.exp (l x)
      = ∑ c, sgqPd c (fun y => g (Y y)) x * ψ c x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [sgq7_chain hU hY hA hdet hg e (hs hx)]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [hψdef]
      ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0, hψz _ x hx]
  -- integrability of the summands
  have hint1 : ∀ c, Integrable (fun x => sgqPd c (fun y => g (Y y)) x * ψ c x) := fun c =>
    sgq7_int hU (K := tsupport φ) (((sgq7_pd_contDiffOn hU hGy c).continuousOn).mul
      (hψ c).continuousOn) hc.isCompact hs (fun x hx => by simp [hψz c x hx])
  have hint2 : ∀ c, Integrable (fun x => g (Y x) * sgqPd c (ψ c) x) := fun c =>
    sgq7_int hU (K := tsupport φ) ((hGy.continuousOn).mul
      (sgq7_pd_contDiffOn hU (hψ c) c).continuousOn) hc.isCompact hs
      (fun x hx => by simp [sgq7_pd_of_ev_zero c (hψev c x hx)])
  -- the integration by parts in each coordinate
  have hIBP : ∀ c, ∫ x, sgqPd c (fun y => g (Y y)) x * ψ c x
      = -∫ x, g (Y x) * sgqPd c (ψ c) x := by
    intro c
    have h := sgq7_dir hU hGy (hψglob c) (hψc c) ((hψsub c).trans hs) (Pi.single c 1)
    simp only [sgqPd]
    rw [h, neg_neg]
  -- the right integrand
  have hR : ∀ x, sgqAdj A l e φ x * Real.exp (l x) = -∑ c, sgqPd c (ψ c) x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxU : x ∈ U := hs hx
      have hBd : ∀ c, DifferentiableAt ℝ (fun y => (A y)⁻¹ c e * φ y) x := fun c =>
        ((((hInv c).mul hφ)).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
      have hEd : DifferentiableAt ℝ (fun y => Real.exp (l y)) x :=
        (hEc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
      have hld : DifferentiableAt ℝ l x :=
        (hl.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
      have hEpd : ∀ c, sgqPd c (fun y => Real.exp (l y)) x = Real.exp (l x) * sgqPd c l x := by
        intro c
        have h1 : HasFDerivAt (fun y => Real.exp (l y))
            (Real.exp (l x) • fderiv ℝ l x) x :=
          (Real.hasDerivAt_exp (l x)).comp_hasFDerivAt x hld.hasFDerivAt
        simp [sgqPd, h1.fderiv]
      have hpd : ∀ c, sgqPd c (ψ c) x = (A x)⁻¹ c e * φ x * (Real.exp (l x) * sgqPd c l x)
          + Real.exp (l x) * sgqPd c (fun y => (A y)⁻¹ c e * φ y) x := by
        intro c
        have h2 : sgqPd c (fun y => (A y)⁻¹ c e * φ y * Real.exp (l y)) x
            = ((A x)⁻¹ c e * φ x) * sgqPd c (fun y => Real.exp (l y)) x
              + Real.exp (l x) * sgqPd c (fun y => (A y)⁻¹ c e * φ y) x :=
          sgq7_pd_mul c (hBd c) hEd
        rw [show sgqPd c (ψ c) x = sgqPd c (fun y => (A y)⁻¹ c e * φ y * Real.exp (l y)) x
          from rfl, h2, hEpd c]
      have hsa : sgqAdj A l e φ x = -(∑ c, sgqPd c (fun y => (A y)⁻¹ c e * φ y) x)
          - φ x * ∑ c, (A x)⁻¹ c e * sgqPd c l x := rfl
      rw [hsa, Finset.sum_congr rfl (fun c _ => hpd c), Finset.sum_add_distrib]
      have hS2 : ∑ c, (A x)⁻¹ c e * φ x * (Real.exp (l x) * sgqPd c l x)
          = φ x * Real.exp (l x) * ∑ c, (A x)⁻¹ c e * sgqPd c l x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have hS1 : ∑ c, Real.exp (l x) * sgqPd c (fun y => (A y)⁻¹ c e * φ y) x
          = Real.exp (l x) * ∑ c, sgqPd c (fun y => (A y)⁻¹ c e * φ y) x :=
        (Finset.mul_sum _ _ _).symm
      rw [hS2, hS1]
      ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hφ0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      have hBz : ∀ c, sgqPd c (fun y => (A y)⁻¹ c e * φ y) x = 0 := fun c =>
        sgq7_pd_of_ev_zero c (Filter.Eventually.mono hφ0 (fun y hy => by simp [hy]))
      simp [sgqAdj, hBz, h0, sgq7_pd_of_ev_zero _ (hψev _ x hx)]
  -- assembly
  have hRint : ∀ x, g (Y x) * sgqAdj A l e φ x * Real.exp (l x)
      = -∑ c, g (Y x) * sgqPd c (ψ c) x := by
    intro x
    rw [mul_assoc, hR x, mul_neg, Finset.mul_sum]
  calc ∫ x, sgqPd e g (Y x) * φ x * Real.exp (l x)
      = ∫ x, ∑ c, sgqPd c (fun y => g (Y y)) x * ψ c x :=
        integral_congr_ae (Filter.Eventually.of_forall hL)
    _ = ∑ c, ∫ x, sgqPd c (fun y => g (Y y)) x * ψ c x :=
        integral_finsetSum _ (fun c _ => hint1 c)
    _ = ∑ c, -∫ x, g (Y x) * sgqPd c (ψ c) x := Finset.sum_congr rfl (fun c _ => hIBP c)
    _ = -∫ x, ∑ c, g (Y x) * sgqPd c (ψ c) x := by
        rw [integral_finsetSum _ (fun c _ => hint2 c), Finset.sum_neg_distrib]
    _ = ∫ x, -∑ c, g (Y x) * sgqPd c (ψ c) x := (integral_neg _).symm
    _ = ∫ x, g (Y x) * sgqAdj A l e φ x * Real.exp (l x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => (hRint x).symm)

/-- Smoothness of the iterated pull-backs of `g`. -/
theorem sgq7_foldr {g : (ι × κ → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (es : List (ι × κ)) :
    ContDiff ℝ (⊤ : ℕ∞) (es.foldr sgqPd g) := by
  induction es with
  | nil => simpa using hg
  | cons e es ih =>
    rw [List.foldr_cons]
    exact sgq7_pd_contDiff ih e

/-- Q7. Successive integrations by parts on the support of the amplitude. -/
theorem sgq_ibp {U : Set (ι × κ → ℝ)} (hU : IsOpen U) {Y : (ι × κ → ℝ) → (ι × κ → ℝ)}
    (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U) {A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hA : ∀ x ∈ U, ∀ i j, A x i j = sgqPd j (fun y => Y y i) x)
    (hdet : ∀ x ∈ U, IsUnit (A x).det) {l : (ι × κ → ℝ) → ℝ}
    (hl : ContDiffOn ℝ (⊤ : ℕ∞) l U) (es : List (ι × κ))
    {g : (ι × κ → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {φ : (ι × κ → ℝ) → ℝ} (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ x, (es.foldr sgqPd g) (Y x) * φ x * Real.exp (l x)) =
      ∫ x, g (Y x) * sgqAdjs A l es φ x * Real.exp (l x) := by
  induction es generalizing φ with
  | nil => simp [sgqAdjs]
  | cons e es ih =>
    rw [List.foldr_cons, sgqAdjs, sgq7_step hU hY hA hdet hl e (sgq7_foldr hg es) hφ hc hs]
    obtain ⟨h1, h2, h3⟩ := sgq7_adj hU hY hA hdet hl e hφ hc hs
    exact ih h1 h2 (h3.trans hs)

end RieszChaos.ProofsB
