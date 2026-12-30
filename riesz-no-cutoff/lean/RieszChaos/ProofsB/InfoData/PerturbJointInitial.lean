module
public import RieszChaos.ProofsB.InfoData.PerturbJointLog
public import RieszChaos.ProofsB.InfoData.PerturbPhaseDecay

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- The exact initial perturbation has all weighted joint jets through
order four uniformly in the enlarged, m^9-rescaled parameter box.
This is the quantitative initial input for the joint Picard iteration. -/
theorem w1_perturb_joint_initial_jets (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∃ K : ℝ,0≤K ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      let S := w1_jointParamScale m ell
      let U := S ⁻¹' w1ReserveBox a ell 0
      let f := fun p : ParameterSpace ell×Phase=>w1PerturbDatum L B h (S p) p.2
      ContDiffOn ℝ 4 f U ∧
      ∀ j : ℕ,j≤4→∀ p∈U,japaneseBracket p.2^10*‖iteratedFDeriv ℝ j f p‖≤K := by
  obtain ⟨D,hD,hlog⟩ := w1_perturb_joint_log_jets M C L
  let C' := fun r=>3*C r
  obtain ⟨A,hA,hdec⟩ := w1_perturb_initial_rapid_decay M C' L 0 (by omega) 10
  let K := (Nat.factorial 4:ℝ)*A*D^4
  have hK : 0≤K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro m ell a B h H
  dsimp only
  let V := ParameterSpace ell×Phase
  let S := w1_jointParamScale m ell
  let U := S ⁻¹' w1ReserveBox a ell 0
  let f := fun p : V=>w1PerturbDatum L B h (S p) p.2
  let G := fun p : V=>Real.log (f p)
  have hu : IsOpen U := (w1_reserve_open a ell 0).preimage S.continuous
  obtain ⟨hc,hb⟩ := hlog m ell a B h H
  change ContDiffOn ℝ 4 G U at hc
  change ∀ j : ℕ,1≤j→j≤4→∀ p∈U,‖iteratedFDeriv ℝ j G p‖≤D at hb
  let h' := fun i z=>3*h i z
  have H' : W1PerturbInput M m ell a C' B h' := w1_perturb_input_scaled H 3 (by norm_num)
  have hη (p : V) (hp : p∈U) : ((3:ℝ)⁻¹ • S p)∈doubledParameterBox a ell := by
    intro i
    have hη' := hp i
    change |(3:ℝ)⁻¹*(S p) i|≤2*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    change |(S p) i|<(6-(0:ℕ))*a at hη'
    norm_num at hη'
    linarith
  have hE (p : V) : w1PerturbDatum L B h' ((3:ℝ)⁻¹ • S p)=w1PerturbDatum L B h (S p) :=
    w1_perturb_datum_scaled L B h 3 (by norm_num) (S p)
  have hpos (p : V) (hp : p∈U) : 0<f p := by
    change 0<w1PerturbDatum L B h (S p) p.2
    rw [←hE p]
    exact (w1_perturb_initial_mass H' _ (hη p hp) L).2.1 p.2
  have hA₀ (p : V) (hp : p∈U) : japaneseBracket p.2^10*f p≤A := by
    have Hdec := hdec m ell a B h' H' _ (hη p hp) p.2
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,hE p,abs_of_pos (hpos p hp)] at Hdec
    exact Hdec
  have he : EqOn f (Real.exp ∘ G) U := fun p hp=>(Real.exp_log (hpos p hp)).symm
  have hf : ContDiffOn ℝ 4 f U := (Real.contDiff_exp.comp_contDiffOn hc).congr he
  refine ⟨hf,?_⟩
  intro j hj p hp
  change japaneseBracket p.2^10*‖iteratedFDeriv ℝ j f p‖≤K
  rw [←iteratedFDerivWithin_of_isOpen j hu hp,iteratedFDerivWithin_congr he hp,
    iteratedFDerivWithin_of_isOpen j hu hp]
  have Hcomp := norm_iteratedFDerivWithin_comp_le (g:=Real.exp) (f:=G)
    Real.contDiff_exp.contDiffOn hc (by exact_mod_cast hj) uniqueDiffOn_univ hu.uniqueDiffOn
    (mapsTo_univ _ _) hp (C:=f p) (D:=D)
    (fun i _=>by rw [iteratedFDerivWithin_univ,w1_norm_exp_jet]; change (Real.exp ∘ G) p≤f p; rw [←he hp])
    (fun i hi hij=>by
      rw [iteratedFDerivWithin_of_isOpen i hu hp]
      exact (hb i hi (hij.trans hj) p hp).trans (by simpa using pow_le_pow_right₀ hD hi))
  -- local comp bound comes in the within form on the open U
  rw [iteratedFDerivWithin_of_isOpen j hu hp] at Hcomp
  refine (mul_le_mul_of_nonneg_left Hcomp (by positivity)).trans ?_
  calc
    _ = (Nat.factorial j:ℝ)*(japaneseBracket p.2^10*f p)*D^j := by ring
    _ ≤ K := by
      unfold K
      exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.factorial_le hj) (hA₀ p hp)
        (mul_nonneg (by positivity) (hpos p hp).le) (by positivity))
        (pow_le_pow_right₀ hD hj) (by positivity) (by positivity)

end RieszChaos.ProofsB
