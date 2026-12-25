module
public import RieszChaos.ProofsB.InfoData.PerturbPhaseGrowth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ContDiff

/-- Elementary exponential domination of every polynomial weight. -/
theorem w1_pow_mul_exp_neg_le_factorial (x : ℝ) (hx : 0≤x) (n : ℕ) :
    x^n*Real.exp (-x)≤(Nat.factorial n:ℝ) := by
  have H := Real.pow_div_factorial_le_exp x hx n
  have hf : 0<(Nat.factorial n:ℝ) := by positivity
  have he := (div_le_iff₀ hf).mp H
  rw [Real.exp_neg]
  exact (mul_inv_le_iff₀ (Real.exp_pos x)).mpr (by simpa [mul_comm] using he)

/-- Norm of every one-dimensional derivative of exp. -/
theorem w1_norm_exp_jet (x : ℝ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j Real.exp x‖=Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he := congrFun (iteratedDeriv_exp_const_mul j 1) x
  simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)] using congrArg norm he

/-- All finite-order initial phase derivatives have rapid decay,
uniform over the full doubled parameter box and the other frozen
blocks. Constants are allowed to depend on L and derivative orders. -/
theorem w1_perturb_initial_rapid_decay (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∀ j≤M+10,∀ k : ℕ,∃ R : ℝ,0≤R ∧
      ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ j (w1PerturbDatum L B h η) z‖≤R := by
  obtain ⟨p,D,hD,hgrowth⟩ := w1_perturb_potential_jet_growth M C L
  let J := ∫ z : Phase, Real.exp (-japaneseBracket z)
  have hJ : 0<J := MeasureTheory.integral_exp_pos w1_perturb_exp_integrable
  let K := 1+3*C 0
  let A := Real.exp K/(Real.exp (-K)*J)
  have hA : 0<A := by unfold A; positivity
  intro j hj k
  let R := (Nat.factorial j:ℝ)*A*D^j*2^(p*j)*(Nat.factorial (k+p*j):ℝ)
  refine ⟨R,by unfold R; positivity,?_⟩
  intro m ell a B h H η hη z
  let V := w1PerturbPotential L B h η
  let Z := ∫ z,w1PerturbWeight L B h η z
  obtain ⟨hi,hpos,_⟩ := w1_perturb_initial_mass H η hη L
  have hZ : 0<Z := by
    have hp := hpos 0
    change 0<w1PerturbWeight L B h η 0/Z at hp
    exact (div_pos_iff.mp hp).resolve_right
      (fun h=>not_lt_of_gt (Real.exp_pos _) h.1) |>.2
  have hiw : Integrable (w1PerturbWeight L B h η) := by
    have he : w1PerturbWeight L B h η = fun z=>w1PerturbDatum L B h η z*Z := by
      funext z
      change _=w1PerturbWeight L B h η z/Z*Z
      field_simp
    rw [he]
    exact hi.mul_const _
  have hZlow : Real.exp (-K)*J≤Z := by
    unfold Z J
    rw [←integral_const_mul]
    exact integral_mono (w1_perturb_exp_integrable.const_mul _) hiw
      (fun z=>(w1_perturb_weight_bounds H η hη L z).1)
  have hW : Real.exp (V z)=w1PerturbWeight L B h η z := rfl
  have hnorm : Z⁻¹*Real.exp (V z)≤A*Real.exp (-japaneseBracket z) := by
    rw [hW]
    calc
      _ = w1PerturbWeight L B h η z/Z := by ring
      _ ≤ (Real.exp K*Real.exp (-japaneseBracket z))/Z :=
        div_le_div_of_nonneg_right (w1_perturb_weight_bounds H η hη L z).2 hZ.le
      _ ≤ (Real.exp K*Real.exp (-japaneseBracket z))/(Real.exp (-K)*J) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hZlow
      _ = _ := by unfold A; ring
  have hV := w1_perturb_potential_smooth H η L
  have hg := hgrowth m ell a B h H η hη
  let U := D*(1+‖z‖)^p
  have hU : 1≤U := one_le_mul_of_one_le_of_one_le hD
    (one_le_pow₀ (by linarith [norm_nonneg z]))
  have he := norm_iteratedFDeriv_comp_le (g:=Real.exp) (f:=V)
    (n:=j) (N:=((M+10:ℕ):ℕ∞)) Real.contDiff_exp hV (by exact_mod_cast hj)
    z (C:=Real.exp (V z)) (D:=U)
    (fun i _=>by rw [w1_norm_exp_jet])
    (fun i hi hij=>(hg i (hij.trans hj) z).trans (by
      change U≤U^i
      exact (pow_one U).symm.le.trans (pow_le_pow_right₀ hU hi)))
  have hf0 : w1PerturbDatum L B h η=fun z=>Z⁻¹ • (Real.exp ∘ V) z := by
    funext z
    unfold w1PerturbDatum
    change w1PerturbWeight L B h η z/Z=Z⁻¹*Real.exp (V z)
    rw [show Real.exp (V z)=w1PerturbWeight L B h η z from rfl]
    ring
  have hcd : ContDiffAt ℝ j (Real.exp ∘ V) z :=
    (Real.contDiff_exp.comp (hV.of_le (by exact_mod_cast hj))).contDiffAt
  rw [hf0,iteratedFDeriv_const_smul_apply' hcd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hZ)]
  have hJz := japaneseBracket_pos z
  have hb := RieszChaos.Proofs.pr_jb_ge z
  have hpoly : (1+‖z‖)^(p*j)≤(2*japaneseBracket z)^(p*j) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ japaneseBracket z^k*(Z⁻¹*(Nat.factorial j*Real.exp (V z)*U^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = Nat.factorial j*(Z⁻¹*Real.exp (V z))*D^j*(1+‖z‖)^(p*j)*japaneseBracket z^k := by
      unfold U
      rw [mul_pow,pow_mul]
      ring
    _ ≤ Nat.factorial j*(A*Real.exp (-japaneseBracket z))*D^j*
        (2*japaneseBracket z)^(p*j)*japaneseBracket z^k := by gcongr
    _ = Nat.factorial j*A*D^j*2^(p*j)*(japaneseBracket z^(k+p*j)*Real.exp (-japaneseBracket z)) := by
      rw [mul_pow,pow_add]; ring
    _ ≤ R := by
      unfold R
      exact mul_le_mul_of_nonneg_left (w1_pow_mul_exp_neg_le_factorial _ hJz.le _) (by positivity)

end RieszChaos.ProofsB
