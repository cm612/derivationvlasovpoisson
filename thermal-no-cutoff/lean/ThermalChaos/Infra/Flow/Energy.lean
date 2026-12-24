module
public import ThermalChaos.Infra.Flow.Lifetime
public import ThermalChaos.Infra.Torus.Prelude
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Energy of a lifted configuration. -/
noncomputable def hamLift (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) : ℝ :=
  (∑ i, (‖(Z i).2‖^2/2 + W g (Z i).1)) -
    s.val * q N * (∑ i, ∑ j ∈ Finset.Ioi i, green g ((Z i).1 - (Z j).1))

def flipVel {N : ℕ} (Z : LiftConfig N) : LiftConfig N := fun i=>((Z i).1,-(Z i).2)

/-- Periodicity is true irrespective of whether the spec exists:
the fallback function is zero. -/
theorem fc_torus_periodic : Periodic torusGreen := by
  unfold torusGreen
  split_ifs with h
  · exact (Classical.choose_spec h).periodic
  · intro x k hk
    rfl

/-- Part C Limit/Marginals.lean, gradient_add_of_periodic. -/
theorem fc_gradient_add_of_periodic {f : Pos→ℝ} {k : Pos} (hf : ∀ x,f (x+k)=f x) (x : Pos) :
    gradient f (x+k)=gradient f x := by
  have he : (fun u=>f (u+k))=f := funext hf
  have h2 : fderiv ℝ f (x+k)=fderiv ℝ f x := by rw [← fderiv_comp_add_right,he]
  unfold gradient
  rw [h2]

/-- FC1. -/
theorem fc_shift_invariant {N : ℕ} (s : Sign) (Z : LiftConfig N) (k : Fin N → Pos)
    (hk : ∀ i, k i ∈ lattice) (i : Fin N) :
    particleAcceleration .torus s (fun j => ((Z j).1 + k j, (Z j).2)) i = particleAcceleration .torus s Z i := by
  have he (j : Fin N) : (Z i).1+k i-((Z j).1+k j)=((Z i).1-(Z j).1)+(k i-k j) := by abel
  have hper (j : Fin N) : gradient (green .torus) (((Z i).1-(Z j).1)+(k i-k j)) =
      gradient (green .torus) ((Z i).1-(Z j).1) :=
    fc_gradient_add_of_periodic (fun x=>fc_torus_periodic x (k i-k j) (latticeSub.sub_mem (hk i) (hk j))) _
  have hw : W .torus = (fun _ : Pos=>0) := rfl
  have hw' (x : Pos) : gradient (fun _ : Pos=>(0:ℝ)) x=0 := by unfold gradient;simp
  simp only [particleAcceleration,hw,hw',neg_zero,zero_add,he,hper]

/-- Direct coordinate proof: wrapping shifts by a lattice vector. -/
theorem fc_wrap_shift (x : Pos) : wrapVec x-x∈lattice := by
  intro i
  refine ⟨-Int.floor (x i),?_⟩
  change (x i-(Int.floor (x i):ℝ))-x i= ((-Int.floor (x i):ℤ):ℝ)
  push_cast
  ring

/-- FC2. -/
theorem fc_hamiltonian_project (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) :
    hamiltonian g s (projectConfig g Z) = hamLift g s Z := by
  cases g with
  | trap w => rfl
  | torus =>
    unfold hamiltonian hamLift projectConfig project W wrap
    congr 1
    apply congrArg (fun z : ℝ=>s.val*q N*z)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change torusGreen (wrapVec (Z i).1-wrapVec (Z j).1)=torusGreen ((Z i).1-(Z j).1)
    rw [show wrapVec (Z i).1-wrapVec (Z j).1=((Z i).1-(Z j).1)+((wrapVec (Z i).1-(Z i).1)-(wrapVec (Z j).1-(Z j).1)) by abel]
    exact fc_torus_periodic _ _ (latticeSub.sub_mem (fc_wrap_shift _) (fc_wrap_shift _))

/-- Oddness of an even differentiable potential's gradient off its singular set. -/
theorem fc_gradient_odd_of_even {f : Pos→ℝ} (he : ∀ x,f (-x)=f x)
    (x : Pos) (hd : DifferentiableAt ℝ f (-x)) :
    gradient f (-x) = -gradient f x := by
  have h := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).neg)
  have he' : f ∘ (fun x : Pos=>-x)=f := funext he
  rw [he'] at h
  have hf := h.fderiv
  simp only [ContinuousLinearMap.comp_neg,ContinuousLinearMap.comp_id] at hf
  unfold gradient
  rw [hf,map_neg,neg_neg]

/-- Algebra of ordered versus unordered pairs, retaining the orientation
of each row. -/
theorem fc_ordered_pairs {N : ℕ} (A : Fin N→Fin N→ℝ) :
    (∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>j≠i),A i j)=
      ∑ i : Fin N,∑ j∈Finset.Ioi i,(A i j+A j i) := by
  have hi (i : Fin N) : Finset.univ.filter (fun j : Fin N=>j≠i)=
      (Finset.univ.filter (fun j=>i < j)) ∪ (Finset.univ.filter (fun j=>j < i)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    exact ⟨fun h=>(lt_or_gt_of_ne h).symm,fun h=>h.elim ne_of_gt ne_of_lt⟩
  have hd (i : Fin N) : Disjoint (Finset.univ.filter (fun j : Fin N=>i<j)) (Finset.univ.filter (fun j=>j < i)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact (lt_asymm (Finset.mem_filter.mp hj).2) (Finset.mem_filter.mp hj').2
  have hI (i : Fin N) : Finset.Ioi i=Finset.univ.filter (fun j=>i < j) := by ext j;simp
  simp_rw [hi,Finset.sum_union (hd _),Finset.sum_add_distrib,hI]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Cancellation in the mechanical energy derivative. The only input
from the Green proof is the exact evenness clause. -/
theorem fc_energy_derivative_zero (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ}
    (hEven : ∀ x,green g (-x)=green g x) (Y : LiftConfig N) (hY : distinct g Y) :
    (∑ i, (inner ℝ (Y i).2 (particleAcceleration g s Y i)+inner ℝ (gradient (W g) (Y i).1) (Y i).2)) -
      s.val*q N*(∑ i,∑ j∈Finset.Ioi i,inner ℝ (gradient (green g) ((Y i).1-(Y j).1)) ((Y i).2-(Y j).2))=0 := by
  let K := fun i j : Fin N=>gradient (green g) ((Y i).1-(Y j).1)
  let A := fun i j : Fin N=>inner ℝ (K i j) (Y i).2
  have hOdd (i j : Fin N) (hij : i≠j) : K j i= -K i j := by
    have hd : DifferentiableAt ℝ (green g) (-((Y i).1-(Y j).1)) :=
      ((fa_green_smooth g hg).contDiffAt ((fa_singular_closed g).isOpen_compl.mem_nhds (by rw [neg_sub];exact hY j i hij.symm))).differentiableAt (by simp)
    simpa only [K,neg_sub] using fc_gradient_odd_of_even hEven _ hd
  have hPair (i j : Fin N) (hij : i<j) :
      inner ℝ (K i j) ((Y i).2-(Y j).2)=A i j+A j i := by
    unfold A
    rw [hOdd i j hij.ne,inner_neg_left,inner_sub_right]
    ring
  have hP : (∑ i,∑ j∈Finset.Ioi i,inner ℝ (K i j) ((Y i).2-(Y j).2))=
      ∑ i,∑ j∈Finset.Ioi i,(A i j+A j i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j hj=>hPair i j (Finset.mem_Ioi.mp hj)
  have hRow (i : Fin N) :
      inner ℝ (Y i).2 (particleAcceleration g s Y i)+inner ℝ (gradient (W g) (Y i).1) (Y i).2 =
      s.val*q N*(∑ j∈Finset.univ.filter (fun j=>j≠i),A i j) := by
    rw [← real_inner_comm (Y i).2 (particleAcceleration g s Y i)]
    unfold particleAcceleration A K
    rw [inner_add_left,inner_neg_left,real_inner_smul_left,sum_inner]
    ring
  simp_rw [hRow]
  rw [← Finset.mul_sum]
  change s.val*q N*(∑ i,∑ j∈Finset.univ.filter (fun j=>j≠i),A i j)-
    s.val*q N*(∑ i,∑ j∈Finset.Ioi i,inner ℝ (K i j) ((Y i).2-(Y j).2))=0
  rw [hP,fc_ordered_pairs]
  ring

/-- FC3 with the exact evenness clause as a library proof input. -/
theorem fc_energy_const_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S : ℝ)
    (γ : ℝ → LiftConfig N) (h : TrajectoryOn g s Z S γ) (hEven : ∀ x,green g (-x)=green g x) :
    ∀ t ∈ Icc 0 S, hamLift g s (γ t) = hamLift g s Z := by
  have hder (t : ℝ) (ht : t∈Icc 0 S) : HasDerivWithinAt (fun u=>hamLift g s (γ u)) 0 (Icc 0 S) t := by
    have hy := (h.2.2.2 t ht).1
    have hpos (i : Fin N) : HasDerivWithinAt (fun u=>(γ u i).1) (γ t i).2 (Icc 0 S) t :=
      (hasDerivWithinAt_pi.mp (h.2.2.2 t ht).2 i).fst
    have hvel (i : Fin N) : HasDerivWithinAt (fun u=>(γ u i).2) (particleAcceleration g s (γ t) i) (Icc 0 S) t :=
      (hasDerivWithinAt_pi.mp (h.2.2.2 t ht).2 i).snd
    have hkin (i : Fin N) :
        HasDerivWithinAt (fun u=>‖(γ u i).2‖^2/2+W g (γ u i).1)
          (inner ℝ (γ t i).2 (particleAcceleration g s (γ t) i)+inner ℝ (gradient (W g) (γ t i).1) (γ t i).2) (Icc 0 S) t := by
      have h1 := (hvel i).norm_sq.div_const (2:ℝ)
      have h2 := ((fa_W_smooth g).differentiable (by simp) ((γ t i).1)).hasFDerivAt.comp_hasDerivWithinAt t (hpos i)
      rw [← inner_gradient_left] at h2
      convert h1.add h2 using 1
      · rfl
      · ring
    have hpot (i j : Fin N) (hij : i<j) :
        HasDerivWithinAt (fun u=>green g ((γ u i).1-(γ u j).1))
          (inner ℝ (gradient (green g) ((γ t i).1-(γ t j).1)) ((γ t i).2-(γ t j).2)) (Icc 0 S) t := by
      have hg' := (fa_green_smooth g hg).contDiffAt ((fa_singular_closed g).isOpen_compl.mem_nhds (hy i j hij.ne))
      have hh := (hg'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t ((hpos i).sub (hpos j))
      rw [← inner_gradient_left] at hh
      exact hh
    have hh := (HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _=>hkin i)).sub
      ((HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _=>
        HasDerivWithinAt.fun_sum (u:=Finset.Ioi i) (fun j hj=>hpot i j (Finset.mem_Ioi.mp hj)))).const_mul (s.val*q N))
    rw [fc_energy_derivative_zero g hg s hEven (γ t) hy] at hh
    exact hh
  intro t ht
  have hh := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun _ _=>by rw [norm_zero]) (left_mem_Icc.mpr h.1.le) ht
  rw [h.2.1,zero_mul,norm_le_zero_iff,sub_eq_zero] at hh
  exact hh


/-- W is nonnegative in either geometry. -/
theorem fc_W_nonneg (g : Geometry) (x : Pos) : 0≤W g x := by
  cases g <;> simp only [W] <;> positivity

/-- FC4 using the exact absolute kernel estimate and the distance-zero
clause supplied by the Green/geometry block. -/
theorem fc_velocity_bound_of (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (hz : ∀ x y, distance g x y=0 ↔ x-y∈singularSet g)
    (hgreen : ∃ C : ℝ,0<C ∧ ∀ x∉singularSet g,|green g x|≤C*(1+(distance g x 0)⁻¹)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b : ℝ), 0 < b → ∀ Z : LiftConfig N,
      (∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1) →
        ∑ i, ‖(Z i).2‖^2/2 ≤ hamLift g s Z + N * (C * (1 + b⁻¹)) := by
  obtain ⟨C,hC,hG⟩ := hgreen
  refine ⟨C,hC,?_⟩
  intro N b hb Z hsep
  have hq : 0≤q N := by unfold q;positivity
  let B := C*(1+b⁻¹)
  have hB : 0≤B := by dsimp [B];positivity
  have hdist (i j : Fin N) : distance g ((Z i).1-(Z j).1) 0=distance g (Z i).1 (Z j).1 := by
    cases g <;> simp only [distance,sub_zero]
  have hpair (i j : Fin N) (hij : i≠j) : s.val*green g ((Z i).1-(Z j).1)≤B := by
    have hcol : (Z i).1-(Z j).1∉singularSet g := fun h=>by
      have hh := (hz (Z i).1 (Z j).1).mpr h
      linarith [hsep i j hij]
    calc
      _≤|green g ((Z i).1-(Z j).1)| := by cases s <;> simp only [Sign.val,one_mul,neg_mul] <;> first | exact le_abs_self _ | exact neg_le_abs _
      _≤C*(1+(distance g ((Z i).1-(Z j).1) 0)⁻¹) := hG _ hcol
      _≤B := by
        rw [hdist]
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact add_le_add le_rfl (inv_anti₀ hb (hsep i j hij))
  have hsum : (∑ i : Fin N,∑ j∈Finset.Ioi i,s.val*green g ((Z i).1-(Z j).1))≤(N:ℝ)^2*B := by
    calc
      _≤∑ i : Fin N,∑ j∈Finset.Ioi i,B := Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j hj=>hpair i j (Finset.mem_Ioi.mp hj).ne
      _≤∑ i : Fin N,∑ _j : Fin N,B :=
        Finset.sum_le_sum fun i _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>hB)
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have hN : q N*(N:ℝ)^2=N := by
    unfold q
    by_cases h : N=0
    · simp [h]
    · have h' : (N:ℝ)≠0 := by exact_mod_cast h
      field_simp
  have hwork := mul_le_mul_of_nonneg_left hsum hq
  simp_rw [← Finset.mul_sum] at hwork
  have hwork' : s.val*q N*(∑ i : Fin N,∑ j∈Finset.Ioi i,green g ((Z i).1-(Z j).1))≤N*B := by
    calc
      _=q N*(s.val*(∑ i : Fin N,∑ j∈Finset.Ioi i,green g ((Z i).1-(Z j).1))) := by ring
      _≤N*B := by
        rw [← hN,mul_assoc]
        exact hwork
  unfold hamLift
  rw [Finset.sum_add_distrib]
  have hW : 0≤∑ i : Fin N,W g (Z i).1 := Finset.sum_nonneg fun i _=>fc_W_nonneg g (Z i).1
  dsimp [B] at hwork'
  linarith only [hwork',hW]

end ThermalChaos.FlowProofs
