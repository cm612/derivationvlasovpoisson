module

public import RieszChaos.ProofsB.VarSup.PicardReg
public import RieszChaos.ProofsB.VarSup.PicardField

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard

open Set MeasureTheory CoulombCutoff
open scoped ContDiff

/-- Actual Picard data on an open convex rescaled parameter domain.
All force constants are independent of the rank and parameter. -/
structure JointPicard (J ell : ℕ) (T R K A α : ℝ) (s : Set (ParameterSpace ell)) where
  exponent : 2 < α ∧ α < 3
  datum : ParameterSpace ell×Phase→ℝ
  f : ℕ→ParameterSpace ell→ℝ→Phase→ℝ
  φ : ℕ→ParameterSpace ell→ℝ→ℝ→Phase→Phase
  T_nonneg : 0≤T
  R_nonneg : 0≤R
  K_nonneg : 0≤K
  A_nonneg : 0≤A
  s_open : IsOpen s
  s_convex : Convex ℝ s
  datum_reg : ContDiffOn ℝ J datum (s×ˢ univ)
  datum_bound : ∀ j≤J,∀ q∈s×ˢ univ,japaneseBracket q.2^10*‖iteratedFDeriv ℝ j datum q‖≤A
  initial : ∀ p∈s,∀ t z,f 0 p t z=datum (p,z)
  next : ∀ n p,p∈s→∀ t z,f (n+1) p t z=datum (p,φ n p 0 (clampLE T t) z)
  flow : ∀ n p,p∈s→IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α (f n p))) (φ n p)
  amplitude : ∀ n p,p∈s→∀ t x,‖rieszField α (f n p) t x‖≤R
  physical_deriv : ∀ n p,p∈s→∀ t,Differentiable ℝ (rieszField α (f n p) t)
  physical_bound : ∀ n p,p∈s→∀ t x,‖fderiv ℝ (rieszField α (f n p) t) x‖≤K

namespace JointPicard
variable {J ell : ℕ} {T R K A α : ℝ} {s : Set (ParameterSpace ell)}
variable (P : JointPicard J ell T R K A α s)

def density (n : ℕ) (t : ℝ) (q : ParameterSpace ell×Phase) : ℝ := P.f n q.1 t q.2

noncomputable def force (n : ℕ) (t : ℝ) (q : ParameterSpace ell×Pos) : Pos := rieszField α (P.f n q.1) t q.2

def path (n : ℕ) (t r : ℝ) (q : ParameterSpace ell×Phase) : ParameterSpace ell×Phase :=
  (q.1,P.φ n q.1 t r q.2)

noncomputable def phaseField (n : ℕ) (t : ℝ) (q : ParameterSpace ell×Phase) : Phase :=
  (q.2.2,P.force n t (q.1,q.2.1))

noncomputable def fullField (n : ℕ) (t : ℝ) (q : ParameterSpace ell×Phase) : ParameterSpace ell×Phase :=
  (0,P.phaseField n t q)

/-- Smoothness and time-continuity of density jets through order k. -/
def DensityReg (n k : ℕ) : Prop :=
  (∀ t,ContDiffOn ℝ k (P.density n t) (s×ˢ univ)) ∧
    ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.density n q.1) q.2)
      (univ×ˢ (s×ˢ univ))

/-- Same for actual path jets on the whole bounded time square. -/
def PathReg (n k : ℕ) : Prop :=
  (∀ t∈Icc (-T) T,∀ r∈Icc (-T) T,ContDiffOn ℝ k (P.path n t r) (s×ˢ univ)) ∧
  (∀ r∈Icc (-T) T,∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.path n q.1 r) q.2)
    (Icc (-T) T×ˢ (s×ˢ univ))) ∧
  (∀ t,ContDiffOn ℝ k (P.path n 0 (clampLE T t)) (s×ˢ univ)) ∧
  ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.path n 0 (clampLE T q.1)) q.2)
    (univ×ˢ (s×ˢ univ))

/-- Continuous Volterra majorants are functions of distance from zero
in the symmetric clamped time window, not supremum functions. -/
def DensityBound (n j : ℕ) (a : ℝ→ℝ) : Prop :=
  ∀ t q,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ j (P.density n t) q‖≤a |clampLE T t|

/-- Uniform path bounds are needed only between zero and the chosen
signed terminal time. There is no need to bound crossing paths. -/
def PathBound (n j : ℕ) (a : ℝ→ℝ) : Prop :=
  ∀ t∈Icc 0 T,∀ σ : ℝ,|σ|=1→∀ r∈Icc 0 t,∀ q,q.1∈s→
    ‖iteratedFDeriv ℝ j (P.path n (σ*r) (σ*t)) q‖≤a t

set_option maxHeartbeats 350000 in
include P in
theorem clamp_abs_mem (t : ℝ) : |clampLE T t|∈Icc 0 T :=
  ⟨abs_nonneg _,abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [P.T_nonneg]) (min_le_left _ _)⟩⟩

set_option maxHeartbeats 350000 in
include P in
theorem clamp_mem (t : ℝ) : clampLE T t∈Icc (-T) T :=
  abs_le.mp (P.clamp_abs_mem t).2

set_option maxHeartbeats 350000 in
theorem path_maps (n : ℕ) (t r : ℝ) : MapsTo (P.path n t r) (s×ˢ univ) (s×ˢ univ) :=
  fun _ hq => ⟨hq.1, mem_univ _⟩

set_option maxHeartbeats 350000 in
theorem initial_reg (k : ℕ) (hk : k≤J) : P.DensityReg 0 k := by
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  have he (t : ℝ) : EqOn (P.density 0 t) P.datum U := fun q hq=>P.initial q.1 hq.1 t q.2
  have hreg : ContDiffOn ℝ k P.datum U := P.datum_reg.of_le (by exact_mod_cast hk)
  refine ⟨fun t=>hreg.congr (he t),?_⟩
  intro j hj
  have H : ContinuousOn (iteratedFDeriv ℝ j P.datum) U :=
    (hreg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen j hU).symm
  have H' : ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j P.datum q.2) (univ×ˢ U) :=
    H.comp continuous_snd.continuousOn (fun _ hq=>hq.2)
  refine H'.congr ?_
  intro q hq
  dsimp only
  rw [←iteratedFDerivWithin_of_isOpen j hU hq.2,iteratedFDerivWithin_congr (he q.1) hq.2,
    iteratedFDerivWithin_of_isOpen j hU hq.2]

set_option maxHeartbeats 350000 in
theorem initial_bound (j : ℕ) (hj : j≤J) : P.DensityBound 0 j (fun _=>A) := by
  intro t q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  have he : EqOn (P.density 0 t) P.datum U := fun q hq=>P.initial q.1 hq.1 t q.2
  have hq' : q∈U := ⟨hq,mem_univ _⟩
  rw [←iteratedFDerivWithin_of_isOpen j hU hq',iteratedFDerivWithin_congr he hq',
    iteratedFDerivWithin_of_isOpen j hU hq']
  exact P.datum_bound j hj q hq'

set_option maxHeartbeats 350000 in
/-- One rank of C^k regularity, using only bounds on the exact same
weighted density jets. The quantitative path estimate is supplied
separately by the checked variational inequalities. -/
theorem rank_reg (n k : ℕ) (hk1 : 1≤k) (hk : k≤J)
    (hreg : P.DensityReg n k)
    (B : ℝ) (hB : 0≤B) (hb : ∀ j≤k,P.DensityBound n j (fun _=>B)) :
    P.PathReg n k ∧ P.DensityReg (n+1) k := by
  obtain ⟨C,hC,H⟩ := uncut_timed_selfField_jets P.exponent k
  obtain ⟨hE,hEc,hEb⟩ := H s P.s_open (P.f n) (fun _=>B) hreg.1 hreg.2
    (fun _ _=>hB) (fun j hj t q hq=>hb j hj t q hq)
  have hflow (p : ParameterSpace ell) (hp : p∈s) :
      IsTimeDepFlow (CoulombCutoff.vlasovField (fun t x=>P.force n t (p,x))) (P.φ n p) :=
    P.flow n p hp
  have hpreg : P.PathReg n k :=
    joint_flow_window ell k hk1 P.T_nonneg s P.s_open P.s_convex (P.force n) (P.φ n)
      hE hEc ⟨C*B,fun j hj t y hy=>hEb j hj t y hy.1⟩ hflow
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  have hdatum : ContDiffOn ℝ k P.datum U := P.datum_reg.of_le (by exact_mod_cast hk)
  have hdatc (j : ℕ) (hj : j≤k) : ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>
      iteratedFDeriv ℝ j P.datum q.2) (univ×ˢ U) :=
    ((hdatum.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen j hU).symm).comp continuous_snd.continuousOn (fun _ hq=>hq.2)
  have H' := timed_comp_jet k U U hU hU (fun t=>P.path n 0 (clampLE T t))
    (fun (_ : ℝ)=>P.datum) (fun t=>P.path_maps n 0 _) hpreg.2.2.1
    (fun _=>hdatum) hpreg.2.2.2 hdatc
  have he (t : ℝ) : EqOn (P.density (n+1) t) (P.datum ∘ P.path n 0 (clampLE T t)) U :=
    fun q hq=>P.next n q.1 hq.1 t q.2
  refine ⟨hpreg,fun t=>(H'.1 t).congr (he t),?_⟩
  intro j hj
  refine (H'.2 j hj).congr ?_
  intro q hq
  dsimp only
  rw [←iteratedFDerivWithin_of_isOpen j hU hq.2,iteratedFDerivWithin_congr (he q.1) hq.2,
    iteratedFDerivWithin_of_isOpen j hU hq.2]


set_option maxHeartbeats 350000 in
/-- Zero-order weighted density bound, uniform in the Picard rank and parameter. -/
theorem uniform_zero_bound {J : ℕ} {T R K A : ℝ} (hT : 0≤T) (hR : 0≤R) (hA : 0≤A) :
    ∃ B : ℝ,0≤B ∧ ∀ {ell : ℕ} {α : ℝ} {s : Set (ParameterSpace ell)} (P : JointPicard J ell T R K A α s) n,
      P.DensityBound n 0 (fun _=>B) := by
  obtain ⟨B,hB,hbr⟩ := uniform_inverse_bracket hT hR
  refine ⟨B^10*A,mul_nonneg (pow_nonneg (by linarith) _) hA,?_⟩
  intro ell α s P n
  cases n with
  | zero =>
    intro t q hq
    exact (P.initial_bound 0 (Nat.zero_le J) t q hq).trans (le_mul_of_one_le_left P.A_nonneg (one_le_pow₀ hB))
  | succ n =>
    intro t q hq
    rw [norm_iteratedFDeriv_zero,density,P.next n q.1 hq t q.2]
    let y := P.path n 0 (clampLE T t) q
    have hbr' : japaneseBracket q.2≤B*japaneseBracket y.2 :=
      hbr (rieszField α (P.f n q.1)) (P.φ n q.1)
        (fun r _ x=>P.amplitude n q.1 hq r x) (P.flow n q.1 hq)
        (clampLE T t) (P.clamp_mem t) q.2
    have hweight : japaneseBracket q.2^10≤B^10*japaneseBracket y.2^10 := by
      rw [←mul_pow]; exact pow_le_pow_left₀ (japaneseBracket_pos _).le hbr' _
    have hinit := P.datum_bound 0 (Nat.zero_le J) y ⟨hq,mem_univ _⟩
    rw [norm_iteratedFDeriv_zero] at hinit
    change japaneseBracket q.2^10*‖P.datum y‖≤_
    calc
      _≤(B^10*japaneseBracket y.2^10)*‖P.datum y‖ := mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
      _=B^10*(japaneseBracket y.2^10*‖P.datum y‖) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hinit (by positivity)

set_option maxHeartbeats 350000 in
/-- Zero-order weighted bound for the given Picard data. -/
theorem zero_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, P.DensityBound n 0 (fun _ => B) := by
  obtain ⟨B, hB, hbound⟩ := uniform_zero_bound (J := J) (K := K)
    P.T_nonneg P.R_nonneg P.A_nonneg
  exact ⟨B, hB, hbound P⟩

end JointPicard
end RieszChaos.ProofsB.VarSupPicard
