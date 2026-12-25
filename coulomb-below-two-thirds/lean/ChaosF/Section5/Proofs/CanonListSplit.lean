module
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.CanonListAlgebra

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

set_option maxHeartbeats 600000 in
/-- Exact primitive additivity for bounded continuous odd kernels. -/
theorem canon_pcI_add {E : Env} {pad C c t τ : ℝ} (hE : E.Good pad C c)
    (ht : t∈paddedWindow E.T pad) (hcov : Icc t (t+τ)⊆paddedWindow E.T pad)
    (K K₁ K₂ : Pos → Pos) (hEq : ∀ x,K x=K₁ x+K₂ x)
    (hc₁ : Continuous K₁) (hc₂ : Continuous K₂)
    (ho₁ : ∀ x,K₁ (-x)= -K₁ x) (ho₂ : ∀ x,K₂ (-x)= -K₂ x)
    (M : ℝ) (hb₁ : ∀ x,‖K₁ x‖≤M) (hb₂ : ∀ x,‖K₂ x‖≤M)
    (w : ℝ → ℝ) (hw : Continuous w) (z z' : Phase) :
    gen_pcI E.s E.f E.φ K t τ w z z'=gen_pcI E.s E.f E.φ K₁ t τ w z z'+gen_pcI E.s E.f E.φ K₂ t τ w z z' := by
  let P : ℕ → Pos → Pos := fun j=>if j=0 then K₁ else K₂
  have hsum (x : Pos) : K x=∑ j∈Finset.range 2,P j x := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    simp [P,hEq]
  have hPc (j : ℕ) (_ : j∈Finset.range 2) : Continuous (P j) := by unfold P; split <;> assumption
  have hPo (j : ℕ) (_ : j∈Finset.range 2) (x : Pos) : P j (-x)= -P j x := by unfold P; split <;> simp [ho₁,ho₂]
  have hPb (j : ℕ) (_ : j∈Finset.range 2) : ∃ M : ℝ,∀ x,‖P j x‖≤M := by
    refine ⟨M,fun x=>?_⟩
    unfold P
    split
    · exact hb₁ x
    · exact hb₂ x
  unfold gen_pcI
  rw [gen_pc_time_integral_sum hE.data.toDensData hE.vel hE.flow ht hcov hsum hPc hPo hPb hw z z',
    Finset.sum_range_succ,Finset.sum_range_succ]
  simp [P]

/-- Both weighted primitive kernels split exactly and have the symmetry
needed for signed deletion. -/
theorem canon_weight_split {E : Env} {pad C c t : ℝ} (hE : E.Good pad C c)
    (ht : t∈paddedWindow E.T pad) (N : ℕ) (hN : 2≤N)
    (hcov : Icc t (t+scTau N)⊆paddedWindow E.T pad)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (Kt : Pos → Pos)
    (hKt : IsSmoothed Bs (E.K N) (scRho N) Kt) (b : Bool) :
    let K := midK χ Kt N
    let K₁ := radialForce χ K (canonR N)
    let K₂ := fun x=>K x-K₁ x
    let F := fun K z z'=>charge N*gen_pcI E.s E.f E.φ K t (scTau N) (canonWeight (scTau N) b) z z'
    (∀ z z',F K z z'=F K₁ z z'+F K₂ z z') ∧
      (∀ z z',F K₁ z z'=F K₁ z' z) ∧ (∀ z z',F K₂ z z'=F K₂ z' z) := by
  let τ := scTau N
  let K := midK χ Kt N
  let K₁ := radialForce χ K (canonR N)
  let K₂ := fun x=>K x-K₁ x
  let F := fun K z z'=>charge N*gen_pcI E.s E.f E.φ K t τ (canonWeight τ b) z z'
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hKo (x : Pos) : Kt (-x)= -Kt x := by
    obtain ⟨g,hg⟩ := hKt.radial
    rw [hg (-x),hg x,norm_neg,smul_neg]
  have hKc : Continuous K := mid_radialForce_cont χ hχ Kt hKt.smooth.continuous τ
  have ho (x : Pos) : K (-x)= -K x := mid_radialForce_odd χ Kt hKo τ x
  have hK₁c : Continuous K₁ := mid_radialForce_cont χ hχ K hKc _
  have hK₂c : Continuous K₂ := hKc.sub hK₁c
  have ho₁ (x : Pos) : K₁ (-x)= -K₁ x := mid_radialForce_odd χ K ho _ x
  have ho₂ (x : Pos) : K₂ (-x)= -K₂ x := by unfold K₂; rw [ho,ho₁]; abel
  let M := max 0 (Bs 0)*(scRho N^2)⁻¹
  have hM : 0≤M := by positivity
  have hKtbd (x : Pos) : ‖Kt x‖≤M := by
    have hb := hKt.bounds 0 x
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at hb
    have hp : 0<scRho N+‖x‖ := by positivity
    rw [Real.rpow_neg hp.le,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
    exact hb.trans (mul_le_mul (le_max_right _ _)
      (inv_anti₀ (pow_pos hρ 2) (pow_le_pow_left₀ hρ.le (by linarith [norm_nonneg x]) 2))
      (by positivity) (le_max_left _ _))
  have hKbd (x : Pos) : ‖K x‖≤M := by
    change ‖radialForce χ Kt τ x‖≤M
    unfold radialForce
    rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans (hKtbd x)
  have hK₁bd (x : Pos) : ‖K₁ x‖≤M := by
    unfold K₁ radialForce
    rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans (hKbd x)
  have hK₂bd (x : Pos) : ‖K₂ x‖≤2*M :=
    (norm_sub_le _ _).trans (by linarith [hKbd x,hK₁bd x])
  have hsum (z z' : Phase) : F K z z'=F K₁ z z'+F K₂ z z' := by
    unfold F
    rw [canon_pcI_add hE ht hcov K K₁ K₂ (fun x=>by unfold K₂; abel) hK₁c hK₂c ho₁ ho₂ (2*M)
      (fun x=>(hK₁bd x).trans (by linarith)) hK₂bd (canonWeight τ b) (canonWeight_cont τ b) z z',
      mul_add]
  have hsym (K' : Pos → Pos) (ho' : ∀ x,K' (-x)= -K' x) (z z' : Phase) : F K' z z'=F K' z' z := by
    unfold F gen_pcI
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    dsimp only
    rw [gen_centred_symm E.s E.f K' ho' (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')]
  exact ⟨hsum,hsym K₁ ho₁,hsym K₂ ho₂⟩

end ChaosF.Proofs
