module

public import RieszChaos.ProofsB.VarSup.MixtureJets
public import RieszChaos.Setting.ProfileDefs
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter Metric Topology
open scoped ContDiff

/-- On the interior of the larger active parameter box, the same
within-derivative bounds give honest derivatives for differentiation
of the force and mass. -/
theorem varSup_log_jets_open {ell : ℕ} {g : ParameterSpace ell→Phase→ℝ} {a D : ℝ}
    (ha : 0<a) (hJ : VarSupLogJets g a D) :
    ∀ z,ContDiffOn ℝ 3 (fun η=>Real.log (g η z)) (interior (doubledParameterBox a ell)) ∧
      ∀ j : ℕ,1≤j→j≤3→∀ η∈interior (doubledParameterBox a ell),
      ‖iteratedFDeriv ℝ j (fun ξ=>Real.log (g ξ z)) η‖≤D^j := by
  intro z
  refine ⟨(hJ z).1.mono interior_subset,?_⟩
  intro j hj hj3 η hη
  have hn : doubledParameterBox a ell∈𝓝 η := mem_interior_iff_mem_nhds.mp hη
  have hD := (hJ z).1.contDiffAt hn
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv (varSup_doubled_uniqueDiff ha ell) (hD.of_le (by exact_mod_cast hj3)) (interior_subset hη)]
  exact (hJ z).2 j hj hj3 η (interior_subset hη)

/-- Uniform first- and second-directional bounds on any segment
contained in the interior of the enlarged active box. -/
theorem varSup_log_direction {ell : ℕ} {g : ParameterSpace ell→Phase→ℝ} {a D : ℝ}
    (ha : 0<a) (_hD : 0≤D) (hJ : VarSupLogJets g a D) (η v : ParameterSpace ell)
    {r : ℝ} (_hr : 0<r)
    (hη : ∀ s∈Icc (-r) r,η+s • v∈interior (doubledParameterBox a ell)) (z : Phase) :
    let L (s : ℝ) := Real.log (g (η+s • v) z)
    (∀ s∈Icc (-r) r,HasDerivAt L (fderiv ℝ (fun ξ=>Real.log (g ξ z)) (η+s • v) v) s) ∧
    (∀ s∈Icc (-r) r,|deriv L s|≤D*‖v‖) := by
  intro L
  obtain ⟨hreg,hb⟩ := varSup_log_jets_open ha hJ z
  have hd (s : ℝ) (hs : s∈Icc (-r) r) : HasDerivAt L (fderiv ℝ (fun ξ=>Real.log (g ξ z)) (η+s • v) v) s := by
    have h := hreg.contDiffAt (isOpen_interior.mem_nhds (hη s hs))
    have h1 : DifferentiableAt ℝ (fun ξ=>Real.log (g ξ z)) (η+s • v) := h.differentiableAt (by norm_num)
    have hv : HasDerivAt (fun s : ℝ=>η+s • v) v s := by simpa only [id_eq,one_smul] using ((hasDerivAt_id s).smul_const v).const_add η
    exact h1.hasFDerivAt.comp_hasDerivAt s hv
  refine ⟨hd,?_⟩
  intro s hs
  rw [(hd s hs).deriv,←Real.norm_eq_abs]
  have H := hb 1 le_rfl (by omega) (η+s • v) (hη s hs)
  rw [norm_iteratedFDeriv_one, pow_one] at H
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))

theorem varSup_doubled_convex (a : ℝ) (ell : ℕ) :
    Convex ℝ (doubledParameterBox a ell) := by
  have he : doubledParameterBox a ell=⋂ i : Fin ell,(EuclideanSpace.proj (𝕜:=ℝ) i) ⁻¹' Icc (-(2*a)) (2*a) := by
    ext η
    simp only [doubledParameterBox,mem_ofPred_eq,mem_iInter,Set.mem_preimage,Set.mem_Icc,abs_le]
    rfl
  rw [he]
  exact convex_iInter fun i=>(convex_Icc _ _).linear_preimage
    (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap

theorem varSup_smaller_box_interior {a A : ℝ} (h : a<A) (ell : ℕ) :
    doubledParameterBox a ell⊆interior (doubledParameterBox A ell) := by
  let S : Set (ParameterSpace ell) := ⋂ i : Fin ell,{η : ParameterSpace ell | |η i|<2*A}
  have hs : IsOpen S := isOpen_iInter_of_finite fun i=>isOpen_lt
    (continuous_abs.comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous) continuous_const
  have hS : S⊆doubledParameterBox A ell := by
    intro η hη i
    exact (mem_iInter.mp hη i).le
  intro η hη
  apply interior_maximal hS hs
  exact mem_iInter.mpr fun i=>(hη i).trans_lt (by linarith)

theorem varSup_log_derivative_lipschitz {ell : ℕ} {g : ParameterSpace ell→Phase→ℝ} {a D : ℝ}
    (ha : 0<a) (_hD : 0≤D) (hJ : VarSupLogJets g a D) (z : Phase)
    (η ξ : ParameterSpace ell) (hη : η∈interior (doubledParameterBox a ell)) (hξ : ξ∈interior (doubledParameterBox a ell)) :
    ∀ v : ParameterSpace ell,|fderiv ℝ (fun p=>Real.log (g p z)) η v-
      fderiv ℝ (fun p=>Real.log (g p z)) ξ v|≤D^2*‖η-ξ‖*‖v‖ := by
  let S := interior (doubledParameterBox a ell)
  let L := fun p=>Real.log (g p z)
  obtain ⟨hreg,hb⟩ := varSup_log_jets_open ha hJ z
  have hDiff (p : ParameterSpace ell) (hp : p∈S) : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 L) p :=
    (hreg.contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt_iteratedFDeriv (by norm_num)
  have hLip := (varSup_doubled_convex a ell).interior.norm_image_sub_le_of_norm_fderiv_le hDiff
    (fun p hp=>by rw [norm_fderiv_iteratedFDeriv]; exact hb 2 (by omega) (by omega) p hp) hξ hη
  intro v
  let w : Fin 1→ParameterSpace ell := fun _=>v
  have hnorm : ‖iteratedFDeriv ℝ 1 L η-iteratedFDeriv ℝ 1 L ξ‖≤D^2*‖η-ξ‖ := hLip
  have hh := (iteratedFDeriv ℝ 1 L η-iteratedFDeriv ℝ 1 L ξ).le_opNorm w
  rw [sub_apply,iteratedFDeriv_one_apply,iteratedFDeriv_one_apply] at hh
  change ‖fderiv ℝ L η v-fderiv ℝ L ξ v‖≤_ at hh
  have hw : (∏ i : Fin 1,‖w i‖)=‖v‖ := by simp [w]
  rw [hw] at hh
  simpa only [L,Real.norm_eq_abs] using hh.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- A uniform directional derivative Lipschitz bound justifies
continuity of the directional log-score jointly in time and phase,
without differentiating the family in time. -/
theorem varSup_uniform_parameter_derivative {X : Type*} [TopologicalSpace X]
    (g : ℝ→X→ℝ) (D : ℝ→X→ℝ) {r H : ℝ} (hr : 0<r) (hH : 0≤H)
    (hc : ∀ s∈Icc (-r) r,Continuous (g s))
    (hd : ∀ s∈Icc (-r) r,∀ x,HasDerivAt (fun u=>g u x) (D s x) s)
    (hL : ∀ s∈Icc (-r) r,∀ x,|D s x-D 0 x|≤H*|s|) :
    Continuous (D 0) := by
  let δ (n : ℕ) : ℝ := r/((n:ℝ)+1)
  have hδ (n : ℕ) : 0<δ n := by unfold δ; positivity
  have hδr (n : ℕ) : δ n≤r := div_le_self hr.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  let q (n : ℕ) (x : X) := (g (δ n) x-g 0 x)/δ n
  have hq (n : ℕ) : Continuous (q n) :=
    ((hc (δ n) ⟨by linarith [hδ n],hδr n⟩).sub (hc 0 ⟨by linarith,hr.le⟩)).div_const _
  have hbound (n : ℕ) (x : X) : |q n x-D 0 x|≤H*δ n := by
    have hn := hδ n
    have hsub : Icc 0 (δ n)⊆Icc (-r) r := Icc_subset_Icc (by linarith) (hδr n)
    let v (s : ℝ) := g s x-s*D 0 x
    have hv (s : ℝ) (hs : s∈Icc 0 (δ n)) : HasDerivAt v (D s x-D 0 x) s := by
      have H := (hd s (hsub hs) x).sub ((hasDerivAt_id s).mul_const (D 0 x))
      convert H using 1 <;> simp [v]
      funext y; rfl
    have hder (s : ℝ) (hs : s∈Icc 0 (δ n)) : ‖deriv v s‖≤H*δ n := by
      rw [(hv s hs).deriv,Real.norm_eq_abs]
      exact (hL s (hsub hs) x).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hs.1]; exact hs.2) hH)
    have hd' := (convex_Icc (0:ℝ) (δ n)).norm_image_sub_le_of_norm_fderiv_le
      (fun s hs=>(hv s hs).differentiableAt) (fun s hs=>by
        rw [←norm_deriv_eq_norm_fderiv]; exact hder s hs)
      (left_mem_Icc.mpr hn.le) (right_mem_Icc.mpr hn.le)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos hn] at hd'
    rw [show |q n x-D 0 x|=|v (δ n)-v 0|/δ n by
      unfold q v
      rw [show (g (δ n) x-g 0 x)/δ n-D 0 x=(g (δ n) x-δ n*D 0 x-(g 0 x-0*D 0 x))/δ n by field_simp; ring,abs_div,abs_of_pos hn]]
    exact (div_le_iff₀ hn).mpr (by nlinarith)
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have H' : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun n=>le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) tendsto_natCast_atTop_atTop
    simpa only [δ,div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp H').const_mul r
  have hconv : TendstoUniformly q (D 0) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have he : Tendsto (fun n=>H*δ n) atTop (𝓝 0) := by simpa using hlim.const_mul H
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_comm,dist_eq_norm,Real.norm_eq_abs]
    exact (hbound n x).trans_lt hn
  exact hconv.continuous (Frequently.of_forall hq)

/-- The directional parameter score of the actual family is jointly
continuous in time and phase. Uniform parameter log-jet bounds give uniform convergence of the directional
difference quotients. -/
theorem varSup_directional_score_continuous {ell : ℕ} {κ a D : ℝ}
    (ha : 0<a) (hD : 0≤D) (g : ParameterSpace ell→ℝ→Phase→ℝ)
    (η v : ParameterSpace ell) {r : ℝ} (hr : 0<r)
    (hη : ∀ s∈Icc (-r) r,η+s • v∈interior (doubledParameterBox a ell))
    (hp : ∀ ξ∈doubledParameterBox a ell,∀ t∈profileTimeInterval κ,∀ z,0<g ξ t z)
    (hc : ∀ ξ∈doubledParameterBox a ell,Continuous (fun p : (profileTimeInterval κ)×Phase=>g ξ p.1 p.2))
    (hJ : ∀ t∈profileTimeInterval κ,VarSupLogJets (fun ξ=>g ξ t) a D) :
    Continuous (fun p : (profileTimeInterval κ)×Phase=>
      fderiv ℝ (fun ξ=>Real.log (g ξ p.1 p.2)) η v) := by
  let X := (profileTimeInterval κ)×Phase
  let L (s : ℝ) (p : X) := Real.log (g (η+s • v) p.1 p.2)
  let J (s : ℝ) (p : X) := fderiv ℝ (fun ξ=>Real.log (g ξ p.1 p.2)) (η+s • v) v
  have hL : ∀ s∈Icc (-r) r,Continuous (L s) := by
    intro s hs
    have hη' := interior_subset (hη s hs)
    have H := hc _ hη'
    exact H.log fun p=>(hp _ hη' p.1 p.1.property p.2).ne'
  have hder : ∀ s∈Icc (-r) r,∀ p : X,HasDerivAt (fun u=>L u p) (J s p) s := by
    intro s hs p
    exact (varSup_log_direction ha hD (hJ p.1 p.1.property) η v hr hη p.2).1 s hs
  have hLip : ∀ s∈Icc (-r) r,∀ p : X,|J s p-J 0 p|≤(D^2*‖v‖^2)*|s| := by
    intro s hs p
    have h0 : (0:ℝ)∈Icc (-r) r := ⟨by linarith,hr.le⟩
    have H := varSup_log_derivative_lipschitz ha hD (hJ p.1 p.1.property) p.2
      (η+s • v) (η+0 • v) (hη s hs) (hη 0 h0) v
    dsimp only [J] at *
    simp only [zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at H
    change |J s p-J 0 p|≤_
    dsimp only [J]
    simp only [zero_smul,add_zero]
    exact H.trans_eq (by ring)
  have H := varSup_uniform_parameter_derivative L J hr (by positivity : 0≤D^2*‖v‖^2) hL hder hLip
  simpa only [J,zero_smul,add_zero] using H

end RieszChaos.ProofsB
