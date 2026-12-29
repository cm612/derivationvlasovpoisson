module

public import RieszChaos.ProofsB.VarSup.LossPair
public import RieszChaos.ProofsB.VarSup.LossDiverges
public import RieszChaos.ProofsB.VarSup.LossVelocity
public import RieszChaos.ProofsB.VarSup.LossOpen

/-! # The symmetrised first Dyson term on an open rectangle -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

variable {α T t σ : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- If the scaled negative sum has a positive transverse limit, the two
time integrals have arbitrarily negative sum at some positive radius. -/
private theorem varSup_loss_negative {C : ℝ} (ha : 1 < α) (hσ : σ ∈ Ioo 0 t)
    (P Q : ℝ → ℝ → ℝ) (e W A : Pos) (he : ‖e‖ = 1)
    (heW : ⟪e,W⟫_ℝ = 0) (hA : 0 < ⟪A,e⟫_ℝ)
    (hm : ∀ r, Measurable (P r) ∧ Measurable (Q r))
    (hb : ∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc 0 t,
      |P r s| ≤ C * ((r + |s - σ|) / 2) ^ (-α) ∧
      |Q r s| ≤ C * ((r + |s - σ|) / 2) ^ (-α))
    (hl : ∀ u : ℝ, Tendsto (fun r : ℝ => r ^ α * -(P r (σ+r*u) + Q r (σ+r*u)))
      (𝓝[>] 0) (𝓝 ⟪A,rieszKernel α (e + u • W)⟫_ℝ)) (b : ℝ) :
    ∃ r ∈ Ioc (0:ℝ) 1,
      (∫ s in Icc 0 t, P r s) + (∫ s in Icc 0 t, Q r s) < b := by
  let F (r s : ℝ) := -(P r s + Q r s)
  have hmeas (r : ℝ) (_ : 0 < r) : Measurable (F r) := ((hm r).1.add (hm r).2).neg
  have hbd (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |F r s| ≤ (C+C) * ((r + |s - σ|) / 2) ^ (-α) := by
    obtain ⟨hP,hQ⟩ := hb r ⟨hr,hr1⟩ s hs
    unfold F
    rw [abs_neg, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hP hQ)
  obtain ⟨r,hr,hrb⟩ := varSup_loss_diverges ha hσ F e W A he heW hA hmeas hbd hl (-b)
  have hp := varSup_loss_field_integrable hr.1 (P r) (hm r).1 (fun s hs => (hb r hr s hs).1)
  have hq := varSup_loss_field_integrable hr.1 (Q r) (hm r).2 (fun s hs => (hb r hr s hs).2)
  refine ⟨r,hr,?_⟩
  unfold F at hrb
  rw [integral_neg,integral_add hp hq] at hrb
  exact neg_lt_neg_iff.mp hrb

private theorem varSup_loss_time_meas {K : ℝ → Phase → Phase → ℝ}
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2)) (z z' : Phase) :
    Measurable (fun s => K s z z') :=
  hm.comp (show Measurable (fun s : ℝ => (s,z,z')) from measurable_id.prodMk measurable_const)

/-- On a nonempty open product set the signed first order term is
smaller than any prescribed constant. This uses a single fast encounter
centred at half the observation time. -/
theorem varSup_loss_encounter (hf : BaseProfile α T f) (ha : IsRieszExponent α)
    (hΦ : IsVlasovFrame α T f Φ) (ht : t ∈ Ioc 0 T) (b : ℝ) :
    let K := varSupGenerator α T f Φ
    ∃ U V : Set Phase, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      ∀ x ∈ U, ∀ z ∈ V,
        (∫ s in Icc 0 t, K s x z) + (∫ s in Icc 0 t, K s z x) < b := by
  intro K
  let σ := t/2
  have hs : σ ∈ Ioo 0 t := ⟨half_pos ht.1,half_lt_self ht.1⟩
  have hsT : σ ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
  have hσ := Ioo_subset_Icc_self hsT
  obtain ⟨M,hM⟩ := varSup_loss_separation hf hΦ
  obtain ⟨x,v,v',e,κ,hκ,he,hor,hfast,hA⟩ := varSup_loss_velocities hf hσ M
  have hsep := hM σ hσ x v v' e he hor hfast
  let p : Phase := (x,v)
  let q (r : ℝ) : Phase := (x-r • e,v')
  let a := Φ 0 σ p
  let c (r : ℝ) := Φ 0 σ (q r)
  let P (r s : ℝ) := K s a (c r)
  let Q (r s : ℝ) := K s (c r) a
  have hm (z z' : Phase) : Measurable (fun s => K s z z') :=
    varSup_loss_time_meas (K := K) (varSupGenerator_meas hf hΦ ha) z z'
  obtain ⟨C,hC⟩ := varSup_loss_pair_bound hf ha hΦ hσ
  have hb (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) (s : ℝ) (h : s ∈ Icc 0 t) :
      |P r s| ≤ C * ((r + |s - σ|) / 2) ^ (-α) ∧
      |Q r s| ≤ C * ((r + |s - σ|) / 2) ^ (-α) := by
    have h' : s ∈ Icc 0 T := Icc_subset_Icc le_rfl ht.2 h
    have hd := hsep r hr.1 s h'
    refine ⟨hC p (q r) r hr.1 hr.2 s h' hd, hC (q r) p r hr.1 hr.2 s h' ?_⟩
    rw [norm_sub_rev]
    exact hd
  obtain ⟨r,hr,hrb⟩ := varSup_loss_negative ha.1 hs P Q e (v-v')
    (velocityScore f σ (x,v) - velocityScore f σ (x,v')) he hor (hκ.trans_le hA)
    (fun r => ⟨hm a (c r), hm (c r) a⟩) hb
    (varSup_loss_pair_limit hf ha hΦ hsT x v v' e he hor) b
  have hfree (s : ℝ) (h : s ∈ Icc 0 t) :
      position (Φ s 0 a) ≠ position (Φ s 0 (c r)) := by
    have hs' : s ∈ Icc 0 T := Icc_subset_Icc le_rfl ht.2 h
    have hsub : Icc 0 T ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
    have h0 := hsub (left_mem_Icc.mpr hf.hT.le)
    have hcomp := hΦ.characteristics.composition s (hsub hs') 0 h0 σ (hsub hσ)
    dsimp only [a,c]
    rw [hcomp,hcomp]
    have hd : 0 < (r + |s - σ|) / 2 := half_pos (add_pos_of_pos_of_nonneg hr.1 (abs_nonneg _))
    exact sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (hsep r hr.1 s hs')))
  obtain ⟨U,V,hU,hV,hu,hv,hrect⟩ := varSup_loss_open hf ha hΦ ht a (c r) hfree b hrb
  exact ⟨U,V,hU,hV,⟨_,hu⟩,⟨_,hv⟩,hrect⟩

end RieszChaos.ProofsB
