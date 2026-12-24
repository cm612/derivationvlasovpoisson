module
public import RieszChaos.Proofs.PosteriorSelection
public import RieszChaos.Information.PosteriorMeasure

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder
set_option maxHeartbeats 1500000

noncomputable def goodError {ell : ℕ} {Ω : Type*}
    (s : Set (Euc ell)) (l : Euc ell → Ω → ℝ) (B : Euc ell → Mat ell) (N : ℝ)
    (x : Euc ell) (z : Ω) : ℝ :=
  ‖fderivWithin ℝ (fun y => l y z) s x‖ + ‖likelihoodHessianWithin s (fun y => l y z) x+N • B x‖

theorem joint_goodError_measurable {ell : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ) (ha : 0<a) (l : Euc ell → Ω → ℝ)
    (hlm : Measurable (fun p : (doubledParameterBox a ell) × Ω => l p.1 p.2))
    (hl : ∀ z, ContDiffOn ℝ 3 (fun y => l y z) (doubledParameterBox a ell))
    (B : Euc ell → Mat ell) (hB : ContinuousOn B (doubledParameterBox a ell)) (N : ℝ) :
    Measurable (fun p : doubledParameterBox a ell × Ω =>
      goodError (doubledParameterBox a ell) l B N p.1 p.2) := by
  rw [doubled_box_eq_cube a] at hlm hl hB ⊢
  let s := cube (0:Euc ell) (2*a)
  let L := fun p : s × Ω => fderivWithin ℝ (fun y => l y p.2) s p.1
  let H := fun p : s × Ω => likelihoodHessianWithin s (fun y => l y p.2) p.1
  have hL : Measurable L := measurable_clm_of_coordinates L (fun i =>
    joint_score_measurable (2*a) (by positivity) l hlm hl i)
  have hH : Measurable H := measurable_matrix_of_coordinates H (fun i j =>
    joint_hessian_measurable (2*a) (by positivity) l hlm hl i j)
  have hB' : Measurable (fun p : s × Ω => B p.1) := by
    have hs : Continuous (fun p : s => B p) := continuousOn_iff_continuous_restrict.mp hB
    exact hs.measurable.comp measurable_fst
  have hNB : Measurable (fun p : s × Ω => N • B p.1) := hB'.const_smul N
  exact hL.norm.add (hH.add hNB).norm

noncomputable def globallyGoodError {ell : ℕ} {Ω : Type*}
    (a : ℝ) (ha : 0≤a) (l : Euc ell → Ω → ℝ) (B : Euc ell → Mat ell) (N : ℝ)
    (x : Euc ell) (z : Ω) : ℝ :=
  goodError (doubledParameterBox a ell) l B N (toDoubledSubtype a ell ha x) z

theorem globallyGoodError_measurable {ell : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ) (ha : 0<a) (l : Euc ell → Ω → ℝ)
    (hlm : Measurable (fun p : (doubledParameterBox a ell) × Ω => l p.1 p.2))
    (hl : ∀ z, ContDiffOn ℝ 3 (fun y => l y z) (doubledParameterBox a ell))
    (B : Euc ell → Mat ell) (hB : ContinuousOn B (doubledParameterBox a ell)) (N : ℝ) :
    Measurable (Function.uncurry (globallyGoodError a ha.le l B N)) :=
  (joint_goodError_measurable a ha l hlm hl B hB N).comp
    (((measurable_toDoubledSubtype a ell ha.le).comp measurable_fst).prodMk measurable_snd)

theorem globallyGoodError_agree {ell : ℕ} {Ω : Type*}
    (a : ℝ) (ha : 0≤a) (l : Euc ell → Ω → ℝ) (B : Euc ell → Mat ell) (N : ℝ)
    (x : Euc ell) (hx : x∈doubledParameterBox a ell) (z : Ω) :
    globallyGoodError a ha l B N x z = goodError (doubledParameterBox a ell) l B N x z := by
  unfold globallyGoodError
  rw [toDoubledSubtype_coe_of_mem a ell ha hx]

def retained {ell : ℕ} {Ω : Type*} (E : Euc ell → Ω → ℝ) (r G : ℝ)
    (o : Euc ell) (z : Ω) : Prop :=
  ∃ n : ℕ, E (o+r • (unitCubeSample ell n : Euc ell)) z≤2*G

theorem retained_measurable {ell : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (E : Euc ell → Ω → ℝ) (hE : Measurable (Function.uncurry E)) (r G : ℝ) :
    MeasurableSet {p : Euc ell × Ω | retained E r G p.1 p.2} := by
  have he : {p : Euc ell × Ω | retained E r G p.1 p.2} =
    ⋃ n : ℕ, {p | E (p.1+r • (unitCubeSample ell n : Euc ell)) p.2≤2*G} := by
    ext p; simp [retained]
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply measurableSet_le _ measurable_const
  have hmap : Measurable (fun p : Euc ell × Ω => (p.1+r • (unitCubeSample ell n : Euc ell),p.2)) := by fun_prop
  exact hE.comp hmap

theorem retained_of_good {ell : ℕ} {Ω : Type*} (a : ℝ) (ha : 0<a)
    (l : Euc ell → Ω → ℝ) (hl : ∀ z, ContDiffOn ℝ 3 (fun y => l y z) (doubledParameterBox a ell))
    (B : Euc ell → Mat ell) (hB : ContinuousOn B (doubledParameterBox a ell)) (N r G : ℝ)
    (hr : 0<r) (hG : 0<G) (o x : Euc ell) (hx : x∈cube o r)
    (hsub : cube o r ⊆ doubledParameterBox a ell) (z : Ω)
    (hgood : goodError (doubledParameterBox a ell) l B N x z≤G) :
    retained (globallyGoodError a ha.le l B N) r G o z := by
  have hu : UniqueDiffOn ℝ (doubledParameterBox a ell) := by
    rw [doubled_box_eq_cube]; exact cube_uniqueDiff 0 _ (by positivity)
  have hcont := (good_error_continuousOn (doubledParameterBox a ell) hu (fun y => l y z)
    (hl z) B hB N).mono hsub
  obtain ⟨n,hn⟩ := unitCubeSample_approximates o x r hr hx _ hcont G hG hgood
  refine ⟨n,?_⟩
  rw [globallyGoodError_agree a ha.le l B N _ (hsub (unitCubeSample_mem o r hr.le n)) z]
  exact hn

end RieszChaos.Proofs
