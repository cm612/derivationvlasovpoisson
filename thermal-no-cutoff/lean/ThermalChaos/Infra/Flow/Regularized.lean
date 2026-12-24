module
public import ThermalChaos.Infra.Flow.Exit
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.Flow.Dependence
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- Lifted regularized field associated with any position-only acceleration. -/
def fdField {N : ℕ} (a : (Fin N→Pos)→(Fin N→Pos)) (Z : LiftConfig N) : LiftConfig N :=
  fun i=>((Z i).2,a (fun j=>(Z j).1) i)

theorem fdField_lipschitz {N : ℕ} (L : NNReal) (a : (Fin N→Pos)→(Fin N→Pos)) (ha : LipschitzWith L a) :
    LipschitzWith (max 1 L) (fdField a) := by
  apply LipschitzWith.of_dist_le_mul
  intro Z Y
  rw [dist_eq_norm,dist_eq_norm]
  have hpos : ‖(fun j=>(Z j).1)-(fun j=>(Y j).1)‖≤‖Z-Y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j=> (norm_fst_le ((Z-Y) j)).trans (norm_le_pi_norm _ j)
  have hacc := ha.dist_le_mul (fun j=>(Z j).1) (fun j=>(Y j).1)
  simp only [dist_eq_norm] at hacc
  have hacc' := hacc.trans (mul_le_mul_of_nonneg_left hpos L.2)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖((Z i).2-(Y i).2,a (fun j=>(Z j).1) i-a (fun j=>(Y j).1) i)‖≤_
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have h1 := (norm_snd_le ((Z-Y) i)).trans (norm_le_pi_norm (Z-Y) i)
    exact h1.trans (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast le_max_left (1:NNReal) L))
  · have h1 := norm_le_pi_norm (a (fun j=>(Z j).1)-a (fun j=>(Y j).1)) i
    exact h1.trans (hacc'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (1:NNReal) L) (norm_nonneg _)))

/-- FD2: existence, group inverse and measure preservation for Lipschitz
position-only acceleration, via the checked Part A Hamiltonian-flow
theorem. The split and conjugation follow Part A Liouville.lean. -/
theorem fd_reg_flow {N : ℕ} (L : NNReal) (a : (Fin N → Pos) → (Fin N → Pos)) (ha : LipschitzWith L a) :
    ∃ Φ : ℝ → LiftConfig N → LiftConfig N,
      Continuous (Function.uncurry Φ) ∧ (∀ Z, Φ 0 Z = Z) ∧
      (∀ Z t, HasDerivAt (fun r => Φ r Z) (fun i => ((Φ t Z i).2, a (fun k => (Φ t Z k).1) i)) t) ∧
      (∀ t, MeasurePreserving (Φ t) (volume : Measure (LiftConfig N)) volume) ∧
      (∀ t Z, Φ (-t) (Φ t Z) = Z) := by
  have hLip := fdField_lipschitz L a ha
  obtain ⟨Φ,hΦ⟩ := CoulombCutoff.exists_flow_of_lipschitz hLip
  refine ⟨Φ,CoulombCutoff.continuous_flow hLip hΦ,hΦ.zero,hΦ.deriv,?_,CoulombCutoff.flow_neg_comp hLip hΦ⟩
  intro t
  let e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N)
  have hmp : MeasurePreserving e (volume : Measure (LiftConfig N))
      (volume : Measure ((Fin N→Pos)×(Fin N→Pos))) :=
    measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N) (fun _=>volume) (fun _=>volume)
  let G : ℝ→(Fin N→Pos)→(Fin N→Pos) := fun _=>a
  have hGL : ∀ r,LipschitzWith L (G r) := fun _=>ha
  have hc : Continuous (fun p : ℝ×(Fin N→Pos)=>G p.1 p.2) := ha.continuous.comp continuous_snd
  let Ψ : ℝ→ℝ→((Fin N→Pos)×(Fin N→Pos))→((Fin N→Pos)×(Fin N→Pos)) :=
    fun r s x=>e (Φ (r-s) (e.symm x))
  have hf : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.hamField G) Ψ := by
    refine ⟨fun r x=>by simp [Ψ,hΦ.zero],?_⟩
    intro s x r
    have h := (hΦ.deriv (e.symm x) (r-s)).comp_sub_const r s
    have hh := (CoulombCutoff.splitCLM N).hasFDerivAt.comp_hasDerivAt r h
    convert hh using 1
    · rfl
    change CoulombCutoff.hamField G r (e (Φ (r-s) (e.symm x)))=_
    generalize Φ (r-s) (e.symm x)=Z
    exact Prod.ext rfl rfl
  have hM := CoulombCutoff.hamFlow_measurePreserving hc hGL hf t 0
  have hmp' : MeasurePreserving e.symm (volume : Measure ((Fin N→Pos)×(Fin N→Pos))) (volume : Measure (LiftConfig N)) := hmp.symm e
  have hh := (hmp'.comp hM).comp hmp
  convert hh using 1
  funext Z
  simp [Ψ]

/-- Strict distance margin on a time window. Shared with the measurable
survival domain and the regularised-volume proof. -/
def SepOn (g : Geometry) {N : ℕ} (ρ T : ℝ) (γ : ℝ → LiftConfig N) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j → ρ < distance g (γ t i).1 (γ t j).1


/-- Lipschitz extension of the genuine force away from collisions, rather
than a smooth distance cutoff. FD2 only requires Lipschitz acceleration;
using a finite-dimensional extension avoids differentiating the torus
distance at the seams. -/
theorem fd_kernel_extension (g : Geometry) (hg : ValidGeometry g) (ρ : ℝ) (hρ : 0<ρ)
    (hzero : ∀ x y,distance g x y=0↔x-y∈singularSet g)
    (hLip : ∀ x y,|distance g x 0-distance g y 0|≤‖x-y‖)
    (hB : ∃ C : ℝ,0<C ∧ ∀ x∉singularSet g,
      ‖gradient (green g) x‖≤C*(1+(distance g x 0)^(-2:ℝ)) ∧
      ‖fderiv ℝ (gradient (green g)) x‖≤C*(1+(distance g x 0)^(-3:ℝ))) :
    ∃ (K : NNReal) (F : Pos→Pos), LipschitzWith K F ∧
      ∀ x,ρ≤distance g x 0→F x=gradient (green g) x := by
  obtain ⟨C,hC,hCbound⟩ := hB
  let U := {x : Pos | ρ≤distance g x 0}
  let B := C*(1+(ρ/2)^(-2:ℝ))
  let D := C*(1+(ρ/2)^(-3:ℝ))
  have hB0 : 0≤B := by dsimp [B];positivity
  have hD0 : 0≤D := by dsimp [D];positivity
  let K : NNReal := ⟨max D (4*B/ρ),hD0.trans (le_max_left _ _)⟩
  have hsep (x : Pos) (hx : ρ/2≤distance g x 0) : x∉singularSet g := by
    intro h
    have he := (hzero x 0).mpr (by simpa using h)
    linarith
  have hbds (x : Pos) (hx : ρ/2≤distance g x 0) :
      ‖gradient (green g) x‖≤B ∧ ‖fderiv ℝ (gradient (green g)) x‖≤D := by
    obtain ⟨h1,h2⟩ := hCbound x (hsep x hx)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (by linarith) hx (by norm_num))) hC.le),
      h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (by linarith) hx (by norm_num))) hC.le)⟩
  have hgrad := fa_gradient_smooth (fa_singular_closed g).isOpen_compl (fa_green_smooth g hg)
  have hloc : LipschitzOnWith K (gradient (green g)) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    have hx' : ρ/2≤distance g x 0 := by have : ρ≤distance g x 0 := hx;linarith
    have hy' : ρ/2≤distance g y 0 := by have : ρ≤distance g y 0 := hy;linarith
    by_cases hxy : ‖x-y‖≤ρ/2
    · have hs (z : Pos) (hz : z∈closedBall x (ρ/2)) : ρ/2≤distance g z 0 := by
        have hh := hLip x z
        rw [mem_closedBall,dist_eq_norm] at hz
        rw [norm_sub_rev] at hz
        have h1 := le_abs_self (distance g x 0-distance g z 0)
        have h2 : ρ≤distance g x 0 := hx
        linarith
      have hM := (convex_closedBall x (ρ/2)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz=>(hgrad.contDiffAt ((fa_singular_closed g).isOpen_compl.mem_nhds (hsep z (hs z hz)))).differentiableAt (by simp))
        (fun z hz=>(hbds z (hs z hz)).2)
        (by rwa [mem_closedBall,dist_eq_norm,norm_sub_rev] : y∈closedBall x (ρ/2))
        (mem_closedBall_self (by linarith))
      exact (by simpa only [norm_sub_rev x y] using hM : ‖gradient (green g) x-gradient (green g) y‖≤D*‖x-y‖).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have hxy' : ρ/2≤‖x-y‖ := le_of_not_ge hxy
      have h4B : 0≤4*B/ρ := by positivity
      calc
        _≤‖gradient (green g) x‖+‖gradient (green g) y‖ := norm_sub_le _ _
        _≤2*B := by linarith [(hbds x hx').1,(hbds y hy').1]
        _ = (4*B/ρ)*(ρ/2) := by field_simp;ring
        _≤(4*B/ρ)*‖x-y‖ := mul_le_mul_of_nonneg_left hxy' h4B
        _≤_ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  obtain ⟨F,hF,he⟩ := hloc.extend_finite_dimension
  exact ⟨_,F,hF,fun x hx=>(he hx).symm⟩

/-- Trap force is linear. -/
theorem fd_trap_gradient (w : ℝ) (x : Pos) : gradient (W (.trap w)) x=w^2 • x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (w^2/2)
  have h' : HasFDerivAt (W (.trap w)) (w^2 • (InnerProductSpace.toDual ℝ Pos x)) x := by
    convert h using 1
    · funext y
      unfold W
      ring
    · ext y
      simp [InnerProductSpace.toDual_apply_apply,innerSL_apply_apply,smul_eq_mul]
      ring
  have hh := h'.fderiv
  unfold gradient
  rw [hh,map_smul,LinearIsometryEquiv.symm_apply_apply]

theorem fd_W_lipschitz (g : Geometry) : ∃ L : NNReal,LipschitzWith L (gradient (W g)) := by
  cases g with
  | torus =>
    refine ⟨0,?_⟩
    have he : gradient (W .torus)=(fun _ : Pos=>0) := by
      funext x
      change gradient (fun _ : Pos=>(0:ℝ)) x=0
      unfold gradient
      simp
    rw [he]
    exact LipschitzWith.const _
  | trap w =>
    let L : NNReal := ⟨w^2,sq_nonneg _⟩
    refine ⟨L,LipschitzWith.of_dist_le_mul fun x y=>?_⟩
    rw [fd_trap_gradient,fd_trap_gradient,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg w)]
    exact le_rfl

/-- FD1, with the exact quantitative Green and geometry proof inputs. -/
theorem fd_reg_acc_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (hzero : ∀ x y,distance g x y=0↔x-y∈singularSet g)
    (hLip : ∀ x y,|distance g x 0-distance g y 0|≤‖x-y‖)
    (hB : ∃ C : ℝ,0<C ∧ ∀ x∉singularSet g,
      ‖gradient (green g) x‖≤C*(1+(distance g x 0)^(-2:ℝ)) ∧
      ‖fderiv ℝ (gradient (green g)) x‖≤C*(1+(distance g x 0)^(-3:ℝ))) :
    ∃ (L : NNReal) (a : (Fin N → Pos) → (Fin N → Pos)), LipschitzWith L a ∧
      ∀ Z : LiftConfig N, (∀ i j : Fin N, i ≠ j → ρ ≤ distance g (Z i).1 (Z j).1) →
        ∀ i, a (fun k => (Z k).1) i = particleAcceleration g s Z i := by
  obtain ⟨K,F,hF,hagree⟩ := fd_kernel_extension g hg ρ hρ hzero hLip hB
  obtain ⟨Lw,hLw⟩ := fd_W_lipschitz g
  let a := fun X : Fin N→Pos=>fun i=> -gradient (W g) (X i)+(s.val*q N) •
    ∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i-X j)
  let C : ℝ := Lw+|s.val*q N| *(N:ℝ)*2*K
  have hC : 0≤C := by dsimp [C];positivity
  let L : NNReal := ⟨C,hC⟩
  refine ⟨L,a,?_ ,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro X Y
    rw [dist_eq_norm,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hW := hLw.dist_le_mul (X i) (Y i)
    rw [dist_eq_norm,dist_eq_norm] at hW
    have hW' := hW.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (X-Y) i) Lw.2)
    have hF' (j : Fin N) : ‖F (X i-X j)-F (Y i-Y j)‖≤2*K*‖X-Y‖ := by
      have h := hF.dist_le_mul (X i-X j) (Y i-Y j)
      rw [dist_eq_norm,dist_eq_norm] at h
      refine h.trans ?_
      have he : X i-X j-(Y i-Y j)= (X-Y) i-(X-Y) j := by change _=(X i-Y i)-(X j-Y j);abel
      rw [he]
      have h1 := (norm_sub_le ((X-Y) i) ((X-Y) j)).trans (add_le_add (norm_le_pi_norm (X-Y) i) (norm_le_pi_norm (X-Y) j))
      calc
        _≤(K:ℝ)*(‖X-Y‖+‖X-Y‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _=_ := by ring
    have hsum : ‖(∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i-X j))-(∑ j∈Finset.univ.filter (fun j=>j≠i),F (Y i-Y j))‖≤(N:ℝ)*(2*K*‖X-Y‖) := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _=>hF' j).trans ?_)
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc : (Finset.univ.filter (fun j : Fin N=>j≠i)).card≤N := by simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin N=>j≠i))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    change ‖a X i-a Y i‖≤C*‖X-Y‖
    unfold a
    rw [show -gradient (W g) (X i)+(s.val*q N) • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i-X j))-
      (-gradient (W g) (Y i)+(s.val*q N) • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (Y i-Y j))) =
      -(gradient (W g) (X i)-gradient (W g) (Y i))+(s.val*q N) • ((∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i-X j))-(∑ j∈Finset.univ.filter (fun j=>j≠i),F (Y i-Y j))) by rw [smul_sub];abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg,norm_smul,Real.norm_eq_abs]
    unfold C
    nlinarith only [hW',mul_le_mul_of_nonneg_left hsum (abs_nonneg (s.val*q N))]
  · intro Z hsep i
    unfold a particleAcceleration
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have hdist : distance g ((Z i).1-(Z j).1) 0=distance g (Z i).1 (Z j).1 := by cases g <;> simp only [distance,sub_zero]
    exact hagree _ (hdist.symm ▸ hsep i j (Finset.mem_filter.mp hj).2.symm)

end ThermalChaos.FlowProofs
