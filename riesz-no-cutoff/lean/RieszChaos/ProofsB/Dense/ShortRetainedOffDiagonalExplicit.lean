module

public import RieszChaos.ProofsB.Dense.ShortStableCrossingRegion
public import RieszChaos.ProofsB.Dense.ShortRetainedCrossExplicit
public import RieszChaos.ProofsB.Dense.RetainedVelocityCells
public import RieszChaos.ProofsB.SoftVlasovFrameCore

/-! # Actual off-diagonal frame estimate at the required ξ⁶ scale -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric

/-- Stable positive encounters in the actual Vlasov frame give the
off-diagonal grid Frobenius lower bound. All constants preceding ξ
are independent of the shrinking velocity aperture. -/
theorem dense_short_off_diagonal_retained_explicit {T : ℝ} {f : ℝ  →  Phase  →  ℝ}
    (H : LinearisedPropagatorData 2 (T-1) f) (hf : SoftProfileCoulomb T f) (hT : 0<T)
    {CE Cψ : ℝ} (hCψ0 : 0≤Cψ) (hCE0 : 0≤CE)
    (hCψ : ∀ s∈softTimeInterval T,∀ z : Phase,‖velocityScore f s z‖≤Cψ)
    (hCE : ∀ s∈softTimeInterval T,∀ z : Pos,‖rieszField 2 f s z‖≤CE)
    {R F f₀ μ₀ M δ c₀ u : ℝ}
    (hR : 0  ≤  R) (hF : 0 < F) (hf₀ : 0 < f₀) (hμ₀ : 0 < μ₀)
    (hM : 0  ≤  M) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hu : 0 < u) (hu₀ : u  ≤  1/64)
    (hupper : ∀ q ∈ closedBall (0:Phase) (2*R+5), f 0 q  ≤  F)
    (hlow : ∀ q ∈ closedBall (0:Phase) (2*R+5), f₀  ≤  f 0 q) :
    let c := denseShortCrossCoefficient (μ₀^2*tbW^4*(δ/2)^6/32) f₀ F (64*c₀)
    ∀ ξ : ℝ, 0<ξ  →  ξ  ≤  δ/2  →  ξ  ≤  1/8  → 
      ∀ m ≥ denseShortCrossStart (max 1 (8*M/δ)) u+⌈8/ξ⌉₊+1, ∀ t : ℝ, 0<t  →  t  ≤  T  →  t  ≤  1  →  (m:ℝ)^(-(1/2:ℝ))  ≤  t  → 
        AEStronglyMeasurable (fun p : Phase × Phase =>
          J_kernel (pulledBackKernel 2 f H.Φ) t p.1 p.2)
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))  → 
        ∀ x v w e : Pos, 1  ≤  ‖v-w‖  → 
        (∀ σ ∈ Icc (t/4) (3*t/4), ∀ z p : Phase, ‖H.Φ σ 0 z-H.Φ σ 0 p‖  ≤  M*dist z p)  → 
        (∀ σ ∈ Icc (t/4) (3*t/4), ∀ z : Phase, ‖(H.Φ σ 0 z).2-z.2‖  ≤  ξ/4)  → 
        (∀ σ ∈ Icc (t/4) (3*t/4), ∀ r ∈ Ioc 0 (u*t), ∀ p q : Phase,
          (H.Φ σ 0 p,H.Φ σ 0 q) ∈ infoGram_encounterBox
            (closedBall x (δ/2)) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r (δ/2)  → 
          μ₀  ≤  f σ (H.Φ σ 0 p) ∧ μ₀  ≤  f σ (H.Φ σ 0 q) ∧ ‖p‖ ≤ R ∧ ‖q‖ ≤ R)  → 
        (∀ σ ∈ Icc (t/4) (3*t/4), ∀ r ∈ Ioc 0 (u*t), ∀ z z' : Phase,
          (H.Φ σ 0 z,H.Φ σ 0 z') ∈ tbStates x v w e δ r  → 
            c₀/r  ≤  J_kernel (pulledBackKernel 2 f H.Φ) t z z' ∧
            (∀ s ∈ Icc 0 t, (r+|s-σ|)/4  ≤  ‖(H.Φ s 0 z).1-(H.Φ s 0 z').1‖) ∧
            ‖(H.Φ σ 0 z).1-(H.Φ σ 0 z').1‖  ≤  2*r)  → 
        let C := denseVelocityGroup (tbCentres R m) v ξ ∪ denseVelocityGroup (tbCentres R m) w ξ
        c*t*ξ^6*Real.log m ≤
          ∑ q ∈ (C ×ˢ C).filter
            (fun p=>denseVelocitySide v ξ p.1  ≠  denseVelocitySide v ξ p.2),
            (tbEntry H m t q.1 q.2)^2 := by
  classical
  intro c
  let K := max 1 (8*M/δ)
  let V := μ₀^2*tbW^4*(δ/2)^6/32
  let L := 64*c₀
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  have hV : 0<V := by have hp := tbW_pos; dsimp [V]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hWin : profileTimeInterval (T-1)=softTimeInterval T := by
    unfold profileTimeInterval softTimeInterval
    rw [sub_add_cancel]
  let n := denseShortCrossStart K u
  have hCross := dense_short_retained_cross_entry_lower_explicit H hCψ0 hCE0
    (fun s hs=>hCψ s (hWin ▸ hs)) (fun s hs=>hCE s (hWin ▸ hs))
    hR hF hf₀ hV hL hK hu hupper hlow
  intro ξ hξ hξδ hξmax
  intro m hm t ht htT ht1 hmt hJm x v w e hsep hLip hVel hMass hEnc
  change n+⌈8/ξ⌉₊+1 ≤ m at hm
  let C := denseVelocityGroup (tbCentres R m) v ξ ∪ denseVelocityGroup (tbCentres R m) w ξ
  have hC : C ⊆ tbCentres R m := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_filter.mp ha).1
    · exact (Finset.mem_filter.mp ha).1
  have hmR : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  let ε := 2/(m:ℝ)
  have hε : ε  ≤  ξ/4 := by
    have H : 8/ξ ≤ (m:ℝ) := (Nat.le_ceil (8/ξ)).trans
      (by exact_mod_cast (show ⌈8/ξ⌉₊ ≤ m by omega))
    have H' := (div_le_iff₀ hξ).mp H
    exact (div_le_iff₀ hmR).mpr (by nlinarith only [H'])
  have hAP (r : ℝ) (hr : r∈Icc (K/m) (u*t)) :
      ∃ U : Set (Phase × Phase), MeasurableSet U ∧
      ENNReal.ofReal ((V*ξ^6)*(t*r^2))  ≤  ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) U ∧
      ∀ p∈U, ∃ σ∈Icc (t/4) (3*t/4),
        (H.Φ σ 0 p.1,H.Φ σ 0 p.2) ∈ infoGram_encounterBox
          (closedBall x (δ/2)) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r (δ/2) ∧
        ∀ z z' : Phase, dist z p.1  ≤  ε  →  dist z' p.2  ≤  ε  → 
          c₀/r  ≤  J_kernel (pulledBackKernel 2 f H.Φ) t z z' ∧
          (∀ s∈Icc 0 t, (r+|s-σ|)/4  ≤  ‖(H.Φ s 0 z).1-(H.Φ s 0 z').1‖) ∧
          ‖(H.Φ σ 0 z).1-(H.Φ σ 0 z').1‖  ≤  2*r ∧
          denseVelocitySide v ξ z ≠ denseVelocitySide v ξ z' := by
    have hPos : 0<r := (div_pos hK hmR).trans_le hr.1
    have hR64 : r ≤ t/64 := hr.2.trans (by linarith [mul_le_mul_of_nonneg_right hu₀ ht.le])
    have hr1 : r  ≤  1 := by linarith
    have hrc : M*ε  ≤  δ*r/4 := by
      have hd' := (div_le_iff₀ hδ).mp (show 8*M/δ ≤ K from le_max_right _ _)
      have hR' := (div_le_iff₀ hmR).mp hr.1
      dsimp [ε]
      rw [← mul_div_assoc,div_le_iff₀ hmR]
      nlinarith only [hd',mul_le_mul_of_nonneg_right hR' hδ.le]
    have hd' : M*ε  ≤  δ/4 := hrc.trans (by nlinarith [mul_le_mul_of_nonneg_left hr1 hδ.le])
    have henc σ hσ z z' hz := hEnc σ hσ r ⟨hPos,hr.2⟩ z z' hz
    have hOn (σ : ℝ) (hσ : σ∈Icc (t/4) (3*t/4)) : σ∈softTimeInterval T :=
      ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
    apply dense_short_stable_crossing_region H.Φ
      (fun σ hσ=>H.frame.pushes_measure σ (hWin.symm ▸ hOn σ hσ))
      (fun σ hσ=>(hf.regularity.slice_contDiff σ (hOn σ hσ)).continuous.measurable)
      x v w e δ ξ r μ₀ ε M c₀
      hδ.le hξ hξδ hξmax hPos ht hR64 hμ₀.le hε hM hrc hd' hsep hLip hVel
      ?_ henc
    intro σ hσ p hp
    have hσ' : σ∈profileTimeInterval (T-1) := hWin.symm ▸ hOn σ hσ
    let eΦ := H.Φ σ 0
    let inv := H.Φ 0 σ
    have h0 : (0:ℝ)∈profileTimeInterval (T-1) := hWin.symm ▸ (show (0:ℝ)∈softTimeInterval T from ⟨le_rfl,hT.le⟩)
    have he (z : Phase) : eΦ (inv z)=z :=
      (H.frame.characteristics.composition σ hσ' 0 h0 σ hσ' z).trans
        (H.frame.characteristics.identity σ hσ' z)
    have H' := hMass σ hσ r ⟨hPos,hr.2⟩ (inv p.1) (inv p.2) (by
      change (eΦ (inv p.1),eΦ (inv p.2)) ∈ _
      simpa only [he,Prod.eta] using hp)
    change μ₀  ≤  f σ (eΦ (inv p.1)) ∧ μ₀  ≤  f σ (eΦ (inv p.2)) ∧ _ at H'
    rw [he,he] at H'
    exact ⟨H'.1,H'.2.1⟩
  choose U hU hV' hUProp using hAP
  let W (r : ℝ) := if hr : r∈Icc (K/m) (u*t) then U r hr else ∅
  have htp : t∈profileTimeInterval (T-1) := hWin.symm ▸ (show t∈softTimeInterval T from ⟨ht.le,htT⟩)
  exact show c*t*ξ^6*Real.log m ≤ ∑ q ∈ (C ×ˢ C).filter
    (fun p=>denseVelocitySide v ξ p.1≠denseVelocitySide v ξ p.2),(tbEntry H m t q.1 q.2)^2 from by
    refine hCross m (by omega) t ξ htp ht hξ hmt hJm W (denseVelocitySide v ξ) C hC ?_ ?_
    · intro r hr
      rw [show W r = U r hr by exact dif_pos hr]
      refine ⟨hU r hr,?_ ,hV' r hr⟩
      intro p hp
      obtain ⟨σ,hσ,hP,_⟩ := hUProp r hr p hp
      have h := hMass σ hσ r ⟨(div_pos hK hmR).trans_le hr.1,hr.2⟩ p.1 p.2 hP
      exact h.2.2
    · intro r hr p hp
      rw [show W r = U r hr by exact dif_pos hr] at hp
      obtain ⟨σ,hσ,hBox,H'⟩ := hUProp r hr p hp
      refine ⟨σ,⟨by linarith [hσ.1],by linarith [hσ.2]⟩,?_⟩
      intro z z' hz hz'
      have hh := H' z z' hz hz'
      have he : L/(64*r)=c₀/r := by dsimp [L]; ring
      obtain ⟨hGain,hLo,hHi,hSide⟩ := hh
      refine ⟨he.symm ▸ hGain,hLo,hHi,hSide,?_,?_⟩
      · intro hzC
        apply Finset.mem_union_left
        exact dense_buffered_velocity_centre (H.Φ σ 0) _ hzC (hz.trans hε) (hVel σ hσ p.1)
          (mem_closedBall_iff_norm.mp hBox.2.1)
      · intro hzC
        apply Finset.mem_union_right
        exact dense_buffered_velocity_centre (H.Φ σ 0) _ hzC (hz'.trans hε) (hVel σ hσ p.2)
          (mem_closedBall_iff_norm.mp hBox.2.2.1)

end RieszChaos.ProofsB
