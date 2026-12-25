module

public import RieszChaos.Proofs.BeTriple

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable (V : X→X→X→ℝ)

noncomputable def midProjI (j k : X) : ℝ := ∫ i,V i j k ∂μ
noncomputable def midProjK (i j : X) : ℝ := ∫ k,V i j k ∂μ
noncomputable def midProjIK (j : X) : ℝ := ∫ i,midProjK μ V i j ∂μ
noncomputable def midProjRest (i j k : X) : ℝ :=
  V i j k - midProjI μ V j k - midProjK μ V i j + midProjIK μ V j

/-- The N4 separately centered projection decomposition, with the
j-centering retained exactly. Boundedness suffices for all Fubini
steps, and no independence is assumed within a single triple. -/
theorem mid_projection_centered
    (hm : Measurable (fun p : X×X×X=>V p.1 p.2.1 p.2.2))
    {B : ℝ} (hB : 0≤B) (hb : ∀ i j k,|V i j k|≤B)
    (hj : ∀ i k,∫ j,V i j k ∂μ=0) :
    (∀ i j k, |midProjRest μ V i j k|≤4*B) ∧
    Measurable (fun p : X×X×X=>midProjRest μ V p.1 p.2.1 p.2.2) ∧
    (∀ j k,∫ i,midProjRest μ V i j k ∂μ=0) ∧
    (∀ i k,∫ j,midProjRest μ V i j k ∂μ=0) ∧
    (∀ i j,∫ k,midProjRest μ V i j k ∂μ=0) ∧
    Measurable (fun p : X×X=>midProjI μ V p.1 p.2) ∧
    Measurable (fun p : X×X=>midProjK μ V p.1 p.2) ∧
    Measurable (midProjIK μ V) ∧
    (∀ k,∫ j,midProjI μ V j k ∂μ=0) ∧
    (∀ i,∫ j,midProjK μ V i j ∂μ=0) ∧
    (∫ j,midProjIK μ V j ∂μ=0) ∧
    (∀ j,∫ k,midProjI μ V j k ∂μ=midProjIK μ V j) := by
  let I := midProjI μ V
  let K := midProjK μ V
  let J := midProjIK μ V
  have hbounded {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (g : Y→ℝ) (hg : Measurable g) (hgB : ∀ q,|g q|≤B) : Integrable g ρ :=
    (integrable_const B).mono' hg.aestronglyMeasurable (ae_of_all _ fun q=>by simpa [Real.norm_eq_abs] using hgB q)
  have hn {g : X→ℝ} (hg : Measurable g) (hgb : ∀ q,|g q|≤B) : |∫ q,g q ∂μ|≤B := by
    exact abs_integral_le_integral_abs.trans ((integral_mono (hbounded μ g hg hgb).abs (integrable_const B) hgb).trans_eq (by simp))
  have hmi (j k : X) : Measurable (fun i=>V i j k) :=
    hm.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hmj (i k : X) : Measurable (fun j=>V i j k) :=
    hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hmk (i j : X) : Measurable (fun k=>V i j k) :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hIb (j k : X) : |I j k|≤B := hn (hmi j k) (fun i=>hb i j k)
  have hKb (i j : X) : |K i j|≤B := hn (hmk i j) (fun k=>hb i j k)
  have hIm : Measurable (fun p : X×X=>I p.1 p.2) := by
    have H : Measurable (fun p : (X×X)×X=>V p.2 p.1.1 p.1.2) := hm.comp
      (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd))
    exact (H.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have hKm : Measurable (fun p : X×X=>K p.1 p.2) := by
    have H : Measurable (fun p : (X×X)×X=>V p.1.1 p.1.2 p.2) := hm.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (H.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have hJm : Measurable J := by
    have H : Measurable (fun p : X×X=>K p.2 p.1) := hKm.comp measurable_swap
    exact (H.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have hJb (j : X) : |J j|≤B := hn (hKm.comp (measurable_id.prodMk measurable_const)) (fun i=>hKb i j)
  have hi0 (k : X) : ∫ j,I j k ∂μ=0 := by
    have hh : Integrable (fun p : X×X=>V p.1 p.2 k) (μ.prod μ) :=
      hbounded _ _ (hm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) (fun p=>hb _ _ _)
    unfold I midProjI
    rw [←integral_integral_swap hh]
    simp only [hj,integral_zero]
  have hk0 (i : X) : ∫ j,K i j ∂μ=0 := by
    have hh : Integrable (fun p : X×X=>V i p.1 p.2) (μ.prod μ) :=
      hbounded _ _ (hm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))) (fun p=>hb _ _ _)
    unfold K midProjK
    rw [integral_integral_swap hh]
    simp only [hj,integral_zero]
  have hj0 : ∫ j,J j ∂μ=0 := by
    have hh : Integrable (fun p : X×X=>K p.1 p.2) (μ.prod μ) :=
      hbounded _ _ hKm (fun p=>hKb _ _)
    unfold J midProjIK
    change (∫ j,∫ i,K i j ∂μ ∂μ)=0
    rw [←integral_integral_swap hh]
    simp only [hk0,integral_zero]
  have hik (j : X) : ∫ k,I j k ∂μ=J j := by
    have hh : Integrable (fun p : X×X=>V p.1 j p.2) (μ.prod μ) :=
      hbounded _ _ (hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) (fun p=>hb _ _ _)
    unfold I J midProjI midProjIK midProjK
    rw [←integral_integral_swap hh]
  have hfour (a b c d : X→ℝ) (ha : Integrable a μ) (hb : Integrable b μ)
      (hc : Integrable c μ) (hd : Integrable d μ) :
      (∫ q,a q-b q-c q+d q ∂μ)=(∫ q,a q ∂μ)-(∫ q,b q ∂μ)-(∫ q,c q ∂μ)+(∫ q,d q ∂μ) := by
    change (∫ q,(a-b-c+d) q ∂μ)=_
    rw [integral_add' ((ha.sub hb).sub hc) hd,integral_sub' (ha.sub hb) hc,integral_sub' ha hb]
  refine ⟨?_,?_,?_,?_,?_,hIm,hKm,hJm,hi0,hk0,hj0,hik⟩
  · intro i j k
    change |V i j k-I j k-K i j+J j|≤4*B
    obtain ⟨a₁,a₂⟩ := abs_le.mp (hb i j k)
    obtain ⟨b₁,b₂⟩ := abs_le.mp (hIb j k)
    obtain ⟨c₁,c₂⟩ := abs_le.mp (hKb i j)
    obtain ⟨d₁,d₂⟩ := abs_le.mp (hJb j)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change Measurable (fun p : X×X×X=>V p.1 p.2.1 p.2.2-I p.2.1 p.2.2-K p.1 p.2.1+J p.2.1)
    exact ((hm.sub (hIm.comp measurable_snd)).sub (hKm.comp (measurable_fst.prodMk measurable_snd.fst))).add (hJm.comp measurable_snd.fst)
  · intro j k
    change (∫ i,V i j k-I j k-K i j+J j ∂μ)=0
    have hV := hbounded μ _ (hmi j k) (fun i=>hb i j k)
    have hK := hbounded μ _ (hKm.comp (measurable_id.prodMk measurable_const)) (fun i=>hKb i j)
    rw [hfour (fun i=>V i j k) (fun _=>I j k) (fun i=>K i j) (fun _=>J j) hV (integrable_const _) hK (integrable_const _)]
    change I j k-(∫ _ : X,I j k ∂μ)-J j+(∫ _ : X,J j ∂μ)=0
    simp
  · intro i k
    change (∫ j,V i j k-I j k-K i j+J j ∂μ)=0
    have hV := hbounded μ _ (hmj i k) (fun j=>hb i j k)
    have hI := hbounded μ _ (hIm.comp (measurable_id.prodMk measurable_const)) (fun j=>hIb j k)
    have hK := hbounded μ _ (hKm.comp (measurable_const.prodMk measurable_id)) (fun j=>hKb i j)
    have hJ := hbounded μ _ hJm hJb
    rw [hfour (fun j=>V i j k) (fun j=>I j k) (fun j=>K i j) J hV hI hK hJ,hj,hi0,hk0,hj0]
    ring
  · intro i j
    change (∫ k,V i j k-I j k-K i j+J j ∂μ)=0
    have hV := hbounded μ _ (hmk i j) (fun k=>hb i j k)
    have hI := hbounded μ _ (hIm.comp (measurable_const.prodMk measurable_id)) (fun k=>hIb j k)
    rw [hfour (fun k=>V i j k) (fun k=>I j k) (fun _=>K i j) (fun _=>J j) hV hI (integrable_const _) (integrable_const _),hik]
    change K i j-J j-(∫ _ : X,K i j ∂μ)+(∫ _ : X,J j ∂μ)=0
    simp

end RieszChaos.ProofsB
