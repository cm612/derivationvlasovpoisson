module
public import RieszChaos.ProofsB.InfoData.PerturbInitialParamAll

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- The reverse relative-jet estimate, for a positive density written
as an exponential of a parameter log-density. Normalize at the point
before applying the composition estimate; thus the bound is relative
to the actual density and remains valid in the tails. -/
theorem w1_relative_exp_jets {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {u : V→ℝ} {n : ℕ} {D : ℝ}
    (hu : UniqueDiffOn ℝ s) (hd : ContDiffOn ℝ n u s) (hD : 0≤D)
    (hb : ∀ j : ℕ,1≤j→j≤n→∀ x∈s,‖iteratedFDerivWithin ℝ j u s x‖≤D^j) :
    ContDiffOn ℝ n (fun x=>Real.exp (u x)) s ∧
    ∀ j≤n,∀ x∈s,‖iteratedFDerivWithin ℝ j (fun x=>Real.exp (u x)) s x‖≤
      (j.factorial:ℝ)*D^j*Real.exp (u x) := by
  refine ⟨hd.exp,?_⟩
  intro j hj x hx
  let U := fun y=>u y-u x
  have hU : ContDiffOn ℝ n U s := hd.sub contDiffOn_const
  have hUx : U x=0 := sub_self _
  have hC (i : ℕ) (_hi : i≤j) : ‖iteratedFDerivWithin ℝ i Real.exp univ (U x)‖≤1 := by
    rw [hUx]
    have hExp := w1_expAffine_taylor (0:ℝ) (ContinuousLinearMap.id ℝ ℝ)
    have he : (fun x : ℝ=>Real.exp (0+(ContinuousLinearMap.id ℝ ℝ) x))=Real.exp := by simp
    rw [←he,←hExp.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_univ (mem_univ (0:ℝ))]
    simpa using (w1_expAffine_jet_norm (0:ℝ) (ContinuousLinearMap.id ℝ ℝ) (0:ℝ) i)
  have hDb (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i U s x‖≤D^i := by
    unfold U
    rw [iteratedFDerivWithin_sub_const_apply hi hu hx]
    exact hb i hi (hij.trans hj) x hx
  have hcomp := norm_iteratedFDerivWithin_comp_le Real.contDiff_exp.contDiffOn hU (by exact_mod_cast hj)
    uniqueDiffOn_univ hu (mapsTo_univ _ _) hx hC hDb
  have he : (fun y=>Real.exp (u y)) = Real.exp (u x) • (Real.exp ∘ U) := by
    funext y
    change Real.exp (u y)=Real.exp (u x)*Real.exp (u y-u x)
    rw [←Real.exp_add]
    congr 1
    ring
  have hc : ContDiffWithinAt ℝ j (Real.exp ∘ U) s x := (hU.exp.of_le (by exact_mod_cast hj)) x hx
  rw [he,iteratedFDerivWithin_const_smul_apply hc hu hx,
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le).trans_eq (by ring)

/-- Actual normalized initial density parameter jets through any fixed
order, with the stronger m^{3j} relative bound. -/
theorem w1_perturb_initial_density_param {M : ℕ} (C : ℕ→ℝ) (n : ℕ) :
    ∃ K : ℝ,0<K ∧ ∀ (L : ℝ) (m ell : ℕ) (a : ℝ)
      (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h→∀ z : Phase,
      ContDiffOn ℝ n (fun η=>w1PerturbDatum L B h η z) (doubledParameterBox a ell) ∧
      ∀ j≤n,∀ η∈doubledParameterBox a ell,
        ‖iteratedFDerivWithin ℝ j (fun ξ=>w1PerturbDatum L B h ξ z) (doubledParameterBox a ell) η‖≤
        K*(m:ℝ)^(3*j)*w1PerturbDatum L B h η z := by
  obtain ⟨D,hD,hlog⟩ := w1_perturb_initial_param_opnorm (M:=M) C n
  let R := max 1 D
  have hR : 1≤R := le_max_left _ _
  let K := (n.factorial:ℝ)*R^n
  have hfac : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨K,by unfold K; positivity,?_⟩
  intro L m ell a B h H z
  obtain ⟨hc,hb⟩ := hlog L m ell a B h H z
  let s := doubledParameterBox a ell
  let g := fun η=>w1PerturbDatum L B h η z
  let u := fun η=>Real.log (g η)
  have hpu (η : ParameterSpace ell) (hη : η∈s) : 0<g η :=
    (w1_perturb_initial_mass H η hη L).2.1 z
  have he : EqOn g (fun η=>Real.exp (u η)) s :=
    fun η hη=>(Real.exp_log (hpu η hη)).symm
  have hu := w1_doubled_uniqueDiff H.a_pos ell
  have hB (j : ℕ) (hj : 1≤j) (hjn : j≤n) (η : ParameterSpace ell) (hη : η∈s) :
      ‖iteratedFDerivWithin ℝ j u s η‖≤(R*(m:ℝ)^3)^j := by
    rw [mul_pow,←pow_mul]
    exact (hb j hj hjn η hη).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ hR (by omega))) (by positivity))
  obtain ⟨hg,hgd⟩ := w1_relative_exp_jets hu hc (show 0≤R*(m:ℝ)^3 by positivity) hB
  refine ⟨hg.congr he,?_⟩
  intro j hj η hη
  rw [iteratedFDerivWithin_congr he hη j]
  have hh := hgd j hj η hη
  rw [Real.exp_log (hpu η hη),mul_pow,←pow_mul] at hh
  refine hh.trans ?_
  have hfact : (j.factorial:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hj
  have hRj : R^j≤R^n := pow_le_pow_right₀ hR hj
  calc
    _ = ((j.factorial:ℝ)*R^j)*(m:ℝ)^(3*j)*g η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hfact hRj (by positivity) (by positivity)) (by positivity)) (hpu η hη).le

end RieszChaos.ProofsB
