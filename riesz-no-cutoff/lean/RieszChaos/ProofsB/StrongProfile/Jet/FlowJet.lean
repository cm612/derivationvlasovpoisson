module

/-
  Source port of `coulomb-repulsive/lean/RepulsiveChaos/Final/Example/`.
  Copied with reference; declarations and proofs are unchanged.
-/

public import RieszChaos.ProofsB.StrongProfile.Jet.Jet
public import CoulombCutoff.Infra.VP.LocalFlow
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
namespace RepulsiveChaos.ExampleSplit
open MeasureTheory Set CoulombCutoff
open scoped ContDiff NNReal Topology


/-- The exact jet-calculus interfaces needed by the prolongation proof.
They are explicit proof inputs until the separate G-stream is merged. -/
structure FlowJetOps : Prop where
  postcomp : ∀ {ι V W W' : Type} [TopologicalSpace ι]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup W'] [NormedSpace ℝ W'] {w : V→ℝ} {β : ℝ}
      (m : ℕ) (L : W→L[ℝ] W') {g : ι→V→W},
      JetH w β m W g → JetH w β m W' (fun i y=>L (g i y))
  add : ∀ {ι V W : Type} [TopologicalSpace ι]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      {w : V→ℝ} {β : ℝ} (m : ℕ) {g₁ g₂ : ι→V→W},
      JetH w β m W g₁ → JetH w β m W g₂ → JetH w β m W (fun i y=>g₁ i y+g₂ i y)
  reindex : ∀ {ι ι' V W : Type} [TopologicalSpace ι] [TopologicalSpace ι']
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      {w : V→ℝ} {β : ℝ} (m : ℕ) {g : ι→V→W}, JetH w β m W g →
      ∀ {h : ι'→ι}, Continuous h → JetH w β m W (fun i y=>g (h i) y)
  affine : ∀ {ι V V' W : Type} [TopologicalSpace ι]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
      [NormedAddCommGroup W] [NormedSpace ℝ W] {β : ℝ}, 0≤β →
      ∀ (m : ℕ) (L : V'→L[ℝ] V) (c : V) {g : ι→V→W},
      JetH unitW β m W g → JetH unitW β m W (fun i y=>g i (L y+c))
  linear : ∀ {ι V W : Type} [TopologicalSpace ι]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      {β : ℝ}, 0≤β → ∀ {m : ℕ}, 1≤m → ∀ (L : V→L[ℝ] W),
      JetH unitW β m W (fun (_ : ι) y=>L y)
  smooth_compact : ∀ {ι V W : Type} [TopologicalSpace ι]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      {β : ℝ}, 0≤β → β≤1 → ∀ (m : ℕ) {g : V→W},
      ContDiff ℝ ∞ g → HasCompactSupport g → JetH unitW β m W (fun (_ : ι) y=>g y)
  drop : ∀ {ι V W : Type} [TopologicalSpace ι]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      {w : V→ℝ}, SlowW w → ∀ {β : ℝ}, 0≤β → β≤1 →
      ∀ (m : ℕ) {g : ι→V→W}, (∃ K : ℝ,∀ i y,‖g i y‖≤K*w y) →
      JetH w β (m+1) W g → JetH w β m W g
  prod : ∀ {ι V U W Z : Type} [TopologicalSpace ι]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {w₁ w₂ : V→ℝ}, SlowW w₁ → SlowW w₂ → ∀ {β : ℝ}, 0≤β → β≤1 →
      ∀ (m : ℕ) (B : U→L[ℝ] W→L[ℝ] Z) {u : ι→V→U} {v : ι→V→W},
      (∃ K : ℝ,∀ i y,‖u i y‖≤K*w₁ y) → (∃ K : ℝ,∀ i y,‖v i y‖≤K*w₂ y) →
      JetH w₁ β m U u → JetH w₂ β m W v →
      JetH (fun y=>w₁ y*w₂ y) β m Z (fun i y=>B (u i y) (v i y))

/-- Every prolongation input is now discharged by the checked G-stream. -/
theorem flow_jet_ops : FlowJetOps := by
  constructor
  · intros;apply jet_postcomp;assumption
  · intros;apply jet_add <;> assumption
  · intros;apply jet_reindex <;> assumption
  · intros;apply jet_precomp_affine <;> assumption
  · intros;apply jet_linear <;> assumption
  · intros;apply jet_smooth_compact <;> assumption
  · intros;apply jet_drop <;> assumption
  · intros;apply jet_prod <;> assumption

theorem flow_unit_slow {V : Type} [NormedAddCommGroup V] : SlowW (unitW : V→ℝ) :=
  ⟨fun _=>by simp [unitW],1,fun _ _ _=>by simp [unitW]⟩

/-- Drop positive-order unweighted jets without assuming the field or
flow itself is bounded. Only the derivative needs the boundedness input. -/
theorem flow_jet_drop_positive (ops : FlowJetOps) {ι V W : Type} [TopologicalSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {β : ℝ} (hβ0 : 0≤β) (hβ1 : β≤1) (m : ℕ) {g : ι→V→W}
    (h : JetH unitW β (m+2) W g) : JetH unitW β (m+1) W g := by
  rcases h with ⟨hc,hd,hb,hj⟩
  exact ⟨hc,hd,hb,ops.drop flow_unit_slow hβ0 hβ1 m hb hj⟩

theorem flow_jet_two_of (ops : FlowJetOps) {ι V W : Type} [TopologicalSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {β : ℝ} (hβ0 : 0≤β) (hβ1 : β≤1) (m : ℕ) {g : ι→V→W}
    (h : JetH unitW β (m+2) W g) : JetH unitW β 2 W g := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih (flow_jet_drop_positive ops hβ0 hβ1 (m+1) h)

section FlowJet

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]

/-- Positive common bound on the absolute times of a bounded family of pairs. -/
theorem flow_time_box (S : Set (ℝ × ℝ)) (hS : Bornology.IsBounded S) :
    ∃ R : ℝ, 1≤R ∧ ∀ p∈S,p.1∈Icc (-R) R ∧ p.2∈Icc (-R) R := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ×ℝ)).mp hS
  refine ⟨max 1 r,le_max_left _ _,?_⟩
  intro p hp
  have h := hr hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact ⟨abs_le.mp ((le_max_left _ _).trans (h.trans (le_max_right _ _))),abs_le.mp ((le_max_right _ _).trans (h.trans (le_max_right _ _)))⟩

/-- Joint continuity of the initial-point derivative in both times. -/
theorem flow_derivative_joint {K : NNReal} {F : ℝ → X → X}
    (hc : Continuous (Function.uncurry F)) (hd : ∀ t,Differentiable ℝ (F t))
    (hD : Continuous (fun p : ℝ × X=>fderiv ℝ (F p.1) p.2))
    (hK : ∀ t x,‖fderiv ℝ (F t) x‖≤K)
    {φ : ℝ → ℝ → X → X} (hφ : IsTimeDepFlow F φ) :
    Continuous (fun p : ℝ×ℝ×X=>fderiv ℝ (φ p.1 p.2.1) p.2.2) := by
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hd hK
  have hb (r s : ℝ) := flow_fderiv_continuous_bound hc hd hD hK hφ r s
  have hs (r s : ℝ) : φ r s=φ r 0 ∘ φ 0 s := funext fun x=>timedepFlow_comp hc hLip hφ r 0 s x
  have he (r s : ℝ) (x : X) : fderiv ℝ (φ r s) x=(fderiv ℝ (φ r 0) (φ 0 s x)).comp (fderiv ℝ (φ 0 s) x) := by
    rw [hs r s]
    exact fderiv_comp x ((hb r 0).1 _ ) ((hb 0 s).1 _)
  rw [show (fun p : ℝ×ℝ×X=>fderiv ℝ (φ p.1 p.2.1) p.2.2) = (fun p : ℝ×ℝ×X=>(fderiv ℝ (φ p.1 0) (φ 0 p.2.1 p.2.2)).comp (fderiv ℝ (φ 0 p.2.1) p.2.2)) from funext fun p=>he _ _ _]
  have h1 := continuous_fderiv_timedepFlow_final hc hd hD hK hφ 0
  have h2 := continuous_fderiv_timedepFlow_initial hc hd hD hK hφ 0
  have h3 : Continuous (fun p : ℝ×ℝ×X=>φ 0 p.2.1 p.2.2) :=
    (hφ.continuous_joint hLip).comp (continuous_const.prodMk continuous_snd)
  exact (h1.comp (continuous_fst.prodMk h3)).clm_comp (h2.comp continuous_snd)

/-- (F1) First-order bounded Hölder flow jets. -/
theorem flow_jet_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {F : ℝ → X → X}
    (hF : JetH unitW β 1 X F) {φ : ℝ → ℝ → X → X} (hφ : CoulombCutoff.IsTimeDepFlow F φ)
    (S : Set (ℝ × ℝ)) (hS : Bornology.IsBounded S) :
    JetH unitW β 1 X (fun p : S => φ p.1.1 p.1.2) := by
  rcases hF with ⟨hc,hd,⟨k,hk⟩,hD,_,⟨h,hh⟩⟩
  let K : NNReal := ⟨max 0 k,le_max_left _ _⟩
  have hK (t : ℝ) (x : X) : ‖fderiv ℝ (F t) x‖≤K := (by simpa [unitW] using hk t x : ‖fderiv ℝ (F t) x‖≤k).trans (le_max_right _ _)
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hd hK
  obtain ⟨R,hR,hbox⟩ := flow_time_box S hS
  let Λ := max 0 h + 2*K
  have hΛ : 0≤Λ := by dsimp [Λ];positivity
  have hH (t : ℝ) (x y : X) : ‖fderiv ℝ (F t) x-fderiv ℝ (F t) y‖≤Λ*‖x-y‖^β := by
    by_cases hxy : ‖x-y‖≤1
    · exact (by simpa [unitW] using hh t x y hxy : ‖fderiv ℝ (F t) x-fderiv ℝ (F t) y‖≤h*‖x-y‖^β).trans
        (mul_le_mul_of_nonneg_right (by dsimp [Λ];linarith [le_max_right 0 h,show 0≤(K:ℝ) from K.2]) (Real.rpow_nonneg (norm_nonneg _) _))
    · have hh' : 1≤‖x-y‖^β := Real.one_le_rpow (le_of_not_ge hxy) hβ0
      calc
        _ ≤ ‖fderiv ℝ (F t) x‖+‖fderiv ℝ (F t) y‖ := norm_sub_le _ _
        _≤2*K := by linarith [hK t x,hK t y]
        _≤Λ := by dsimp [Λ];linarith [le_max_left 0 h]
        _≤_ := le_mul_of_one_le_right hΛ hh'
  let B := Real.exp ((K:ℝ)*(2*R))
  have hB : 0≤B := Real.exp_nonneg _
  have htime (r s : ℝ) (hr : r∈Icc (-R) R) (hs : s∈Icc (-R) R) : |r-s|≤2*R := by
    apply abs_le.mpr
    exact ⟨by linarith [hr.1,hs.2],by linarith [hr.2,hs.1]⟩
  have hBd (r s : ℝ) (hr : r∈Icc (-R) R) (hs : s∈Icc (-R) R) (x : X) :
      ‖fderiv ℝ (φ r s) x‖≤B :=
    ((flow_fderiv_continuous_bound hc hd hD hK hφ r s).2.2 x).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htime r s hr hs) K.2))
  have hparam : Continuous (fun p : S×X=> (p.1.1.1,p.1.1.2,p.2)) :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
  have hcont := (hφ.continuous_joint hLip).comp hparam
  have hdiff (p : S) : Differentiable ℝ (φ p.1.1 p.1.2) := (flow_fderiv_continuous_bound hc hd hD hK hφ _ _).1
  have hbd (p : S) (x : X) : ‖fderiv ℝ (φ p.1.1 p.1.2) x‖≤B*unitW x := by
    simpa [unitW] using hBd _ _ (hbox p.1 p.2).1 (hbox p.1 p.2).2 x
  refine ⟨hcont,hdiff,⟨B,hbd⟩,(flow_derivative_joint hc hd hD hK hφ).comp hparam,⟨B,hbd⟩,?_⟩
  refine ⟨Λ*B^β*(2*R)*Real.exp (2*K*(2*R)),?_⟩
  intro p x y hxy
  obtain ⟨hr,hs⟩ := hbox p.1 p.2
  have hφH (τ : ℝ) (hτ : τ∈Icc (-R) R) (x y : X) (_ : ‖x-y‖≤1) :
      ‖φ τ p.1.2 x-φ τ p.1.2 y‖≤B*‖x-y‖^(1:ℝ) := by
    rw [Real.rpow_one]
    exact (timedepFlow_lipschitz_in_initial hLip hφ τ p.1.2 x y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htime τ _ hτ hs) K.2)) (norm_nonneg _))
  have hh := flow_fderiv_holder_of_nonneg hc hd hD hK hφ hΛ hβ0 hB (fun t _ x y=>hH t x y) hs hφH _ hr x y hxy
  rw [one_mul] at hh
  refine hh.trans ?_
  simp only [unitW,mul_one]
  have ht := htime _ _ hr hs
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (show 0≤2*(K:ℝ) by positivity))
  gcongr

/-- (F2) Smooth cutoff on the finite-dimensional derivative space. -/
theorem exists_cutoff (R : ℝ) :
    ∃ χ : (X →L[ℝ] X) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ A : X →L[ℝ] X, ‖A‖ ≤ R → χ A = 1) ∧ ∀ A, 0 ≤ χ A ∧ χ A ≤ 1 := by
  let b : ContDiffBump (0 : X →L[ℝ] X) :=
    ⟨max 1 R,max 1 R+1,lt_of_lt_of_le zero_lt_one (le_max_left _ _),by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,?_,fun A=>⟨b.nonneg,b.le_one⟩⟩
  intro A hA
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hA.trans (le_max_right _ _)


/-- (F4) The identification holds even though the frozen statement
imposes no smoothness on the cutoff away from its plateau.  Inside the
strict window the derivative trajectory lies strictly inside the plateau;
local Gronwall uniqueness and connectedness extend equality, and continuity
handles the two endpoints. -/
theorem augFlow_eq {β : ℝ} {G : ℝ → X → X} (hG : JetH unitW β 2 X G) {K : ℝ}
    (hK : ∀ t y, ‖fderiv ℝ (G t) y‖ ≤ K) (L : ℝ) {χ : (X →L[ℝ] X) → ℝ}
    (hχ : ∀ A : X →L[ℝ] X, ‖A‖ ≤ Real.exp (K * L) → χ A = 1)
    {φ : ℝ → ℝ → X → X} {ψ : ℝ → ℝ → X × (X →L[ℝ] X) → X × (X →L[ℝ] X)}
    (hφ : CoulombCutoff.IsTimeDepFlow G φ)
    (hψ : CoulombCutoff.IsTimeDepFlow (augField χ G) ψ) :
    ∀ r s : ℝ, |r - s| ≤ L → ∀ y : X,
      ψ r s (y, ContinuousLinearMap.id ℝ X) = (φ r s y, fderiv ℝ (φ r s) y) := by
  have hK0 : 0≤K := (norm_nonneg _).trans (hK 0 0)
  let k : NNReal := ⟨K,hK0⟩
  have hKn : ∀ t y,‖fderiv ℝ (G t) y‖≤k := hK
  rcases hG with ⟨hc,hd,_,hD,_,_,_⟩
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hd hKn
  intro r s hrs y
  let z := (y,ContinuousLinearMap.id ℝ X)
  let A := fun t=> (ψ t s z).2
  let B := fun t=>fderiv ℝ (φ t s) y
  have hfirst (t : ℝ) : (ψ t s z).1=φ t s y := by
    have he := timedep_ode_unique hLip
      (f:=fun t=>(ψ t s z).1) (g:=fun t=>φ t s y)
      (fun t=>(hψ.deriv s z t).fst) (fun t=>hφ.deriv s y t) (a:=s) (by simp [hφ.self,hψ.self,z])
    exact congrFun he t
  let Q := fun t=>fderiv ℝ (G t) (φ t s y)
  have hAd (t : ℝ) : HasDerivAt A (χ (A t) • (Q t).comp (A t)) t := by
    have h := (hψ.deriv s z t).snd
    change HasDerivAt A (χ (A t) • (fderiv ℝ (G t) (ψ t s z).1).comp (A t)) t at h
    rw [hfirst t] at h
    exact h
  have hBd (t : ℝ) : HasDerivAt B ((Q t).comp (B t)) t :=
    flow_fderiv_hasDerivAt_of_continuous hc hd hD hKn hφ s y t
  have hA0 : A s=ContinuousLinearMap.id ℝ X := by simp [A,hψ.self,z]
  have hB0 : B s=ContinuousLinearMap.id ℝ X := flow_fderiv_self hφ s y
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun t=>(hAd t).continuousAt
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun t=>(hBd t).continuousAt
  have hBound (t : ℝ) : ‖B t‖≤Real.exp (K*|t-s|) :=
    (flow_fderiv_continuous_bound hc hd hD hKn hφ t s).2.2 y
  have hEq (t₀ t₁ : ℝ) (h₀ : A t₀=B t₀)
      (hsmall : ∀ t∈uIcc t₀ t₁,χ (A t)=1) : A t₁=B t₁ := by
    let D := fun t=> A t-B t
    let D' := fun t=>χ (A t) • (Q t).comp (A t)-(Q t).comp (B t)
    have hD' (t : ℝ) : HasDerivAt D (D' t) t := (hAd t).sub (hBd t)
    have hD0 : D t₀=0 := sub_eq_zero.mpr h₀
    have hg : ∀ t∈uIcc t₀ t₁,‖D' t‖≤K*‖D t‖+0 := by
      intro t ht
      unfold D'
      rw [hsmall t ht,one_smul,← ContinuousLinearMap.comp_sub,add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hK _ _) (norm_nonneg _))
    have h := norm_le_gronwall_two_sided hD' hg hD0 hK0 (le_refl (0:ℝ))
    simp only [zero_mul,norm_le_zero_iff] at h
    exact sub_eq_zero.mp h
  apply Prod.ext (hfirst r)
  change A r=B r
  by_cases hKz : K=0
  · have hQ (t : ℝ) : Q t=0 := norm_le_zero_iff.mp (hKz ▸ hK t (φ t s y))
    have hAconst : A=fun _=>A s := eq_of_fderiv_eq
      (fun t=>(hAd t).differentiableAt) (differentiable_const _)
      (fun t=>by rw [(hAd t).hasFDerivAt.fderiv];simp [hQ t]) s rfl
    have hBconst : B=fun _=>B s := eq_of_fderiv_eq
      (fun t=>(hBd t).differentiableAt) (differentiable_const _)
      (fun t=>by rw [(hBd t).hasFDerivAt.fderiv];simp [hQ t]) s rfl
    rw [hAconst,hBconst,hA0,hB0]
  have hKpos : 0<K := lt_of_le_of_ne hK0 (Ne.symm hKz)
  by_cases hLz : L=0
  · have he : r=s := sub_eq_zero.mp (abs_nonpos_iff.mp (hLz ▸ hrs))
    subst r
    rw [hA0,hB0]
  have hLpos : 0<L := lt_of_le_of_ne ((abs_nonneg _).trans hrs) (Ne.symm hLz)
  let U := Ioo (s-L) (s+L)
  let E := {t : ℝ | A t=B t}
  have hEc : IsClosed E := isClosed_eq hAc hBc
  have hUo : IsOpen U := isOpen_Ioo
  have hUe : IsOpen (U∩E) := by
    apply Metric.isOpen_iff.mpr
    intro t ht
    have htL : |t-s|<L := abs_lt.mpr ⟨by linarith [ht.1.1],by linarith [ht.1.2]⟩
    have hAt : ‖A t‖<Real.exp (K*L) := by
      rw [show A t=B t from ht.2]
      exact lt_of_le_of_lt (hBound t) (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left htL hKpos))
    have hsmall : ∀ᶠ q in 𝓝 t,‖A q‖<Real.exp (K*L) :=
      (hAc.norm.continuousAt.eventually_lt continuousAt_const hAt)
    obtain ⟨ε,hε,hεball⟩ := Metric.mem_nhds_iff.mp hsmall
    obtain ⟨δ,hδ,hδball⟩ := Metric.isOpen_iff.mp hUo t ht.1
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    intro q hq
    have hq' : dist q t<min ε δ := hq
    refine ⟨hδball (lt_of_lt_of_le hq' (min_le_right _ _)),hEq t q ht.2 ?_⟩
    intro u hu
    have hdist : dist u t≤dist q t := by simpa only [Real.dist_eq] using abs_sub_left_of_mem_uIcc hu
    exact hχ _ (le_of_lt (hεball (lt_of_le_of_lt hdist (lt_of_lt_of_le hq' (min_le_left _ _)))))
  have hU : U⊆U∩E := by
    apply isPreconnected_Ioo.subset_of_closure_inter_subset hUe
    · have hUs : s∈U := ⟨by linarith,by linarith⟩
      have hEs : s∈E := hA0.trans hB0.symm
      exact ⟨s,hUs,hUs,hEs⟩
    · intro t ht
      exact ⟨ht.2,closure_minimal inter_subset_right hEc ht.1⟩
  have hUc : closure U⊆E := closure_minimal (fun t ht=>(hU ht).2) hEc
  apply hUc
  change r∈closure (Ioo (s-L) (s+L))
  rw [closure_Ioo (by linarith : s-L≠s+L)]
  exact ⟨by linarith [(abs_le.mp hrs).1],by linarith [(abs_le.mp hrs).2]⟩


/-- (F3) Prolongation, conditional only on the explicitly packaged
G-stream theorems. -/
theorem augField_jet_of (ops : FlowJetOps) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {χ : (X →L[ℝ] X) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {G : ℝ → X → X}
    (hG : JetH unitW β (m + 1) X G) :
    JetH unitW β m (X × (X →L[ℝ] X)) (augField χ G) := by
  let Y := X × (X→L[ℝ] X)
  let P := X→L[ℝ] X
  let fst := ContinuousLinearMap.fst ℝ X P
  let snd := ContinuousLinearMap.snd ℝ X P
  let inl := ContinuousLinearMap.inl ℝ X P
  let inr := ContinuousLinearMap.inr ℝ X P
  let cut := fun A : P=>χ A • A
  have hcut : ContDiff ℝ ∞ cut := hχ.smul contDiff_id
  have hcutc : HasCompactSupport cut := by
    change HasCompactSupport (χ • (fun A : P=>A))
    exact hχc.smul_right
  have hcut0 : ∃ K : ℝ,∀ (t : ℝ) (A : P),‖cut A‖≤K*unitW A := (ops.smooth_compact (ι:=ℝ) hβ0 hβ1 0 hcut hcutc).2.1
  have hcutm := ops.smooth_compact (ι:=ℝ) hβ0 hβ1 m hcut hcutc
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have hGm := flow_jet_drop_positive ops hβ0 hβ1 n hG
  have hG1 := ops.affine hβ0 (n+1) fst 0 hGm
  have hG1' : JetH unitW β (n+1) X (fun t (p : Y)=>G t p.1) := by simpa [fst] using hG1
  have hfirst := ops.postcomp (n+1) inl hG1'
  have hD : JetH unitW β (n+1) P (fun t y=>fderiv ℝ (G t) y) := hG.2.2.2
  have hDb : ∃ K : ℝ,∀ t y,‖fderiv ℝ (G t) y‖≤K*unitW y := hG.2.2.1
  have hD1 : JetH unitW β (n+1) P (fun t (p : Y)=>fderiv ℝ (G t) p.1) := by
    simpa [fst] using ops.affine hβ0 (n+1) fst 0 hD
  have hcut1 : JetH unitW β (n+1) P (fun (_ : ℝ) (p : Y)=>cut p.2) := by
    simpa [snd] using ops.affine hβ0 (n+1) snd 0 hcutm
  have hD1b : ∃ K : ℝ,∀ t (p : Y),‖fderiv ℝ (G t) p.1‖≤K*unitW p := by
    obtain ⟨K,hK⟩ := hDb
    exact ⟨K,fun t p=>hK t p.1⟩
  have hcut1b : ∃ K : ℝ,∀ (t : ℝ) (p : Y),‖cut p.2‖≤K*unitW p := by
    obtain ⟨K,hK⟩ := hcut0
    exact ⟨K,fun t p=>hK t p.2⟩
  have hprod := ops.prod flow_unit_slow flow_unit_slow hβ0 hβ1 (n+1)
    (ContinuousLinearMap.compL ℝ X X X) hD1b hcut1b hD1 hcut1
  have hsecond : JetH unitW β (n+1) P (fun t (p : Y)=>χ p.2 • (fderiv ℝ (G t) p.1).comp p.2) := by
    have hw : (fun y : Y=>unitW y*unitW y)=unitW := by funext y;simp [unitW]
    rw [hw] at hprod
    have he : (fun t (p : Y)=>ContinuousLinearMap.compL ℝ X X X (fderiv ℝ (G t) p.1) (cut p.2)) =
      (fun t (p : Y)=>χ p.2 • (fderiv ℝ (G t) p.1).comp p.2) := by funext t p;simp [cut,ContinuousLinearMap.comp_smul]
    rw [he] at hprod
    exact hprod
  have hsecond' := ops.postcomp (n+1) inr hsecond
  have hsum := ops.add (n+1) hfirst hsecond'
  have he : (fun t (p : Y)=>inl (G t p.1)+inr (χ p.2 • (fderiv ℝ (G t) p.1).comp p.2))=augField χ G := by
    funext t p
    simp [augField,inl,inr]
  rw [he] at hsum
  exact hsum

/-- (F5) Induction on the order, generalising the ambient space so that the
induction hypothesis applies to the prolonged phase space. -/
theorem flow_jet_of (ops : FlowJetOps) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V],
      1≤m → ∀ {F : ℝ→V→V}, JetH unitW β m V F →
      ∀ {φ : ℝ→ℝ→V→V}, IsTimeDepFlow F φ →
      ∀ (S : Set (ℝ×ℝ)), Bornology.IsBounded S →
      JetH unitW β m V (fun p : S=>φ p.1.1 p.1.2) := by
  induction m with
  | zero => intro V _ _ _ _ hm;omega
  | succ n ih =>
    intro V _ _ _ _ hm F hF φ hφ S hS
    cases n with
    | zero => exact flow_jet_one hβ0 hβ1 hF hφ S hS
    | succ n =>
      obtain ⟨R,hR,hbox⟩ := flow_time_box S hS
      have hF2 : JetH unitW β 2 V F := flow_jet_two_of ops hβ0 hβ1 n hF
      have hc : Continuous (Function.uncurry F) := hF2.1
      have hd : ∀ t,Differentiable ℝ (F t) := hF2.2.1
      have hD : Continuous (fun p : ℝ×V=>fderiv ℝ (F p.1) p.2) := hF2.2.2.2.1
      obtain ⟨k,hk⟩ := hF2.2.2.1
      let K : NNReal := ⟨max 0 k,le_max_left _ _⟩
      have hK (t : ℝ) (x : V) : ‖fderiv ℝ (F t) x‖≤K := (by simpa [unitW] using hk t x : ‖fderiv ℝ (F t) x‖≤k).trans (le_max_right _ _)
      have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hd hK
      let Y := V × (V→L[ℝ] V)
      obtain ⟨χ,hχ,hχc,hχone,_⟩ := exists_cutoff (X:=V) (Real.exp (K*(2*R)))
      let G := augField χ F
      have hG : JetH unitW β (n+1) Y G := augField_jet_of ops hβ0 hβ1 (by omega) hχ hχc hF
      obtain ⟨k₁,hk₁⟩ := hG.2.2.1
      let K₁ : NNReal := ⟨max 0 k₁,le_max_left _ _⟩
      have hK₁ (t : ℝ) (x : Y) : ‖fderiv ℝ (G t) x‖≤K₁ :=
        (by simpa [unitW] using hk₁ t x : ‖fderiv ℝ (G t) x‖≤k₁).trans (le_max_right _ _)
      obtain ⟨ψ,hψ⟩ := exists_flow_of_lipschitz_timedep hG.1 (lipschitzWith_of_fderiv_bound_of_differentiable hG.2.1 hK₁)
      have hψJ : JetH unitW β (n+1) Y (fun p : S=>ψ p.1.1 p.1.2) :=
        ih (by omega) hG hψ S hS
      have hAf := ops.affine hβ0 (n+1) (ContinuousLinearMap.inl ℝ V (V→L[ℝ] V)) (0,ContinuousLinearMap.id ℝ V) hψJ
      have hPost := ops.postcomp (n+1) (ContinuousLinearMap.snd ℝ V (V→L[ℝ] V)) hAf
      have htime (p : S) : |p.1.1-p.1.2|≤2*R := by
        have ⟨hr,hs⟩ := hbox p.1 p.2
        exact abs_le.mpr ⟨by linarith [hr.1,hs.2],by linarith [hr.2,hs.1]⟩
      have he : (fun (p : S) (y : V)=> (ContinuousLinearMap.snd ℝ V (V→L[ℝ] V))
        (ψ p.1.1 p.1.2 ((ContinuousLinearMap.inl ℝ V (V→L[ℝ] V)) y+(0,ContinuousLinearMap.id ℝ V)))) =
        (fun p y=>fderiv ℝ (φ p.1.1 p.1.2) y) := by
        funext p y
        have hEq := augFlow_eq hF2 (fun t y=>hK t y) (2*R) hχone hφ hψ p.1.1 p.1.2 (htime p) y
        simpa using congrArg Prod.snd hEq
      rw [he] at hPost
      have hparam : Continuous (fun p : S×V=> (p.1.1.1,p.1.1.2,p.2)) :=
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
      refine ⟨(hφ.continuous_joint hLip).comp hparam,?_,⟨Real.exp (K*(2*R)),?_⟩,hPost⟩
      · intro p
        exact (flow_fderiv_continuous_bound hc hd hD hK hφ _ _).1
      · intro p x
        simpa [unitW] using ((flow_fderiv_continuous_bound hc hd hD hK hφ p.1.1 p.1.2).2.2 x).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htime p) K.2))

/-- F3, the frozen statement, with its library proof inputs discharged. -/
theorem augField_jet {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {χ : (X →L[ℝ] X) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {G : ℝ → X → X}
    (hG : JetH unitW β (m + 1) X G) :
    JetH unitW β m (X × (X →L[ℝ] X)) (augField χ G) :=
  augField_jet_of flow_jet_ops hβ0 hβ1 hm hχ hχc hG

/-- F5, the frozen generic high-order flow theorem. -/
theorem flow_jet {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m) {F : ℝ → X → X}
    (hF : JetH unitW β m X F) {φ : ℝ → ℝ → X → X} (hφ : CoulombCutoff.IsTimeDepFlow F φ)
    (S : Set (ℝ × ℝ)) (hS : Bornology.IsBounded S) :
    JetH unitW β m X (fun p : S => φ p.1.1 p.1.2) :=
  flow_jet_of flow_jet_ops hβ0 hβ1 m hm hF hφ S hS

end FlowJet
end RepulsiveChaos.ExampleSplit
