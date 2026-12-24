module
public import RieszChaos.Proofs.PosteriorLikelihood

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology
set_option maxHeartbeats 1000000

noncomputable def unitCubeSample (ell : ℕ) (n : ℕ) : cube (0 : Euc ell) 1 :=
  letI : Nonempty (cube (0 : Euc ell) 1) := ⟨⟨0,by intro i; simp⟩⟩
  Classical.choose (exists_dense_seq (cube (0 : Euc ell) 1)) n

theorem unitCubeSample_dense (ell : ℕ) : DenseRange (unitCubeSample ell) := by
  letI : Nonempty (cube (0 : Euc ell) 1) := ⟨⟨0,by intro i; simp⟩⟩
  exact Classical.choose_spec (exists_dense_seq (cube (0 : Euc ell) 1))

theorem unitCubeSample_mem {ell : ℕ} (o : Euc ell) (r : ℝ) (hr : 0≤r) (n : ℕ) :
    o+r • (unitCubeSample ell n : Euc ell) ∈ cube o r := by
  intro i
  change |o i+r*(unitCubeSample ell n : Euc ell) i-o i|≤r
  rw [show o i+r*(unitCubeSample ell n : Euc ell) i-o i=r*(unitCubeSample ell n : Euc ell) i by ring,abs_mul,abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr (by simpa using (unitCubeSample ell n).property i)

theorem unitCubeSample_approximates {ell : ℕ} (o g : Euc ell) (r : ℝ) (hr : 0<r)
    (hg : g∈cube o r) (F : Euc ell → ℝ) (hF : ContinuousOn F (cube o r))
    (G : ℝ) (hG : 0<G) (hgood : F g≤G) :
    ∃ n : ℕ, F (o+r • (unitCubeSample ell n : Euc ell))≤2*G := by
  let u := r⁻¹ • (g-o)
  have hu : u∈cube (0:Euc ell) 1 := by
    intro i
    change |r⁻¹*(g i-o i)-0|≤1
    rw [sub_zero,abs_mul,abs_of_nonneg (by positivity : 0≤r⁻¹)]
    exact (mul_le_mul_of_nonneg_left (hg i) (by positivity)).trans_eq (by field_simp)
  let u' : cube (0:Euc ell) 1 := ⟨u,hu⟩
  let f := fun x : cube (0:Euc ell) 1 => o+r • (x:Euc ell)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hm : MapsTo f univ (cube o r) := by
    intro x _
    intro i
    change |o i+r*(x:Euc ell) i-o i|≤r
    rw [show o i+r*(x:Euc ell) i-o i=r*(x:Euc ell) i by ring,abs_mul,abs_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (by simpa using x.property i)
  have hcont : Continuous (F ∘ f) := continuousOn_univ.mp (hF.comp hf.continuousOn hm)
  have he : f u'=g := by dsimp [f,u',u]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]; abel
  have hopen : IsOpen ((F ∘ f) ⁻¹' Iio (2*G)) := isOpen_Iio.preimage hcont
  have hmem : u' ∈ (F ∘ f) ⁻¹' Iio (2*G) := by
    change F (f u')<2*G
    rw [he]; linarith
  obtain ⟨n,hn⟩ := (unitCubeSample_dense ell).exists_mem_open hopen ⟨u',hmem⟩
  exact ⟨n,le_of_lt hn⟩

theorem likelihoodHessian_continuousOn {ell : ℕ} (s : Set (Euc ell)) (hs : UniqueDiffOn ℝ s)
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l s) :
    ContinuousOn (likelihoodHessianWithin s l) s := by
  have h := hl.continuousOn_iteratedFDerivWithin (m := 2) (by norm_num) hs
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (continuous_eval_const _).comp_continuousOn h

theorem good_error_continuousOn {ell : ℕ} (s : Set (Euc ell)) (hs : UniqueDiffOn ℝ s)
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l s) (B : Euc ell → Mat ell)
    (hB : ContinuousOn B s) (N : ℝ) :
    ContinuousOn (fun x => ‖fderivWithin ℝ l s x‖+‖likelihoodHessianWithin s l x+N • B x‖) s :=
  by
    have h1 : ContinuousOn (fun x => ‖fderivWithin ℝ l s x‖) s :=
      (hl.continuousOn_fderivWithin hs (by norm_num)).norm
    have hsB : ContinuousOn (fun x => N • B x) s := by
      exact hB.const_smul N
    have h2 : ContinuousOn (fun x => likelihoodHessianWithin s l x+N • B x) s :=
      (likelihoodHessian_continuousOn s hs l hl).add hsB
    exact h1.add h2.norm

theorem fisher_continuousOn {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a Cstar : ℝ) (m : ℕ) (ha : 0<a) (hCs : 0<Cstar)
    (hp : ∀ x∈doubledParameterBox a ell, IsPositiveProbabilityDensity (g x))
    (hd : paramLogDerivativeBound g a m Cstar) (hFI : fisherEntryIntegrable g a) :
    ContinuousOn (fisherMatrix g a) (doubledParameterBox a ell) := by
  intro x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let A := Cstar*(m:ℝ)^9
  let B := Cstar*(m:ℝ)^18
  let L := fun y : Euc ell => (ell:ℝ)*A*‖y-x‖
  let K := fun y : Euc ell => (ell:ℝ)*B*‖y-x‖
  let F := fun y : Euc ell => (ell:ℝ)*(2*A*K y + A^2*Real.exp (L y)*L y)
  have hcont : Continuous F := by dsimp [F,L,K]; fun_prop
  have hzero : F x=0 := by simp [F,L,K]
  have hlim : Tendsto F (𝓝[doubledParameterBox a ell] x) (𝓝 0) := by
    rw [←hzero]; exact hcont.continuousAt.continuousWithinAt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact fisher_matrix_difference g a Cstar m ha hCs hp hd hFI x y hx hy

end RieszChaos.Proofs
