module

public import RieszChaos.ProofsB.Dense.EncounterAcrossScales
public import RieszChaos.ProofsB.InfoGram.EncounterCount

/-! # Lower Frobenius bound on cross-group entries of the actual grid -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric
open scoped ENNReal

/-- Once the stable crossing regions are identified on the two separate
groups of bumps, their measured mass gives the full logarithmic
off-diagonal lower bound with exactly ξ⁶. -/
theorem dense_retained_cross_entry_lower {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (h : PathLossProfile T f)
    {R F f₀ V L K U₀ : ℝ} (hR : 0 ≤ R) (hF : 0<F) (hf₀ : 0<f₀)
    (hV : 0<V) (hL : 0<L) (hK : 0<K) (hU₀ : 0<U₀)
    (hupper : ∀ q ∈ closedBall (0:Phase) (2*R+5), f 0 q ≤ F)
    (hlow : ∀ q ∈ closedBall (0:Phase) (2*R+5), f₀ ≤ f 0 q) :
    ∃ c : ℝ, 0<c ∧ ∃ n : ℕ, ∀ m ≥ n, ∀ (t ξ : ℝ),
      0<t → t ≤ T → 0<ξ → (m:ℝ)^(-(1/2:ℝ)) ≤ t →
      AEStronglyMeasurable (fun p : Phase × Phase =>
        J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) →
      ∀ (U : ℝ→Set (Phase × Phase)) (side : Phase→Bool) (C : Finset Phase),
      C ⊆ tbCentres R m →
      (∀ r ∈ Icc (K/m) (U₀*t), MeasurableSet (U r) ∧
        (∀ p∈U r, ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) ∧
        ENNReal.ofReal ((V*ξ^6)*(t*r^2))  ≤  ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (U r)) →
      (∀ r ∈ Icc (K/m) (U₀*t), ∀ p ∈ U r, ∃ σ ∈ Icc 0 t,
        ∀ z z' : Phase, dist z p.1 ≤ 2/(m:ℝ) → dist z' p.2 ≤ 2/(m:ℝ) →
          L/(64*r)  ≤  J_kernel (pulledBackKernel 2 f D.Φ) t z z' ∧
          (∀ s ∈ Icc 0 t, (r+|s-σ|)/4 ≤ ‖(D.Φ s 0 z).1-(D.Φ s 0 z').1‖) ∧
          ‖(D.Φ σ 0 z).1-(D.Φ σ 0 z').1‖ ≤ 2*r ∧ side z ≠ side z' ∧
          (z∈tbCentres R m → z∈C) ∧ (z'∈tbCentres R m → z'∈C)) →
      c*t*ξ^6*Real.log m  ≤ 
        ∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1 ≠ side p.2),
          (tbEntry D m t q.1 q.2)^2 := by
  classical
  have hW := tbW_pos
  have hlog : 0<Real.log 16 := Real.log_pos (by norm_num)
  let B := V*(f₀*tbW^2/4^6)^4/(64^2*(F^2*tbW^4))
  have hB : 0<B := by dsimp [B]; positivity
  let c := B*L^2/(4*Real.log 16)
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨n,hn⟩ := infoGram_encounter_radii K U₀ hK hU₀
  refine ⟨c,hc,n+1,?_⟩
  intro m hm t ξ ht htT hξ hmt hJm U side C hC hVol hcross
  have hm1 : 1 ≤ m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hwidth : 1/(m:ℝ) ≤ 2/(m:ℝ) := div_le_div_of_nonneg_right (by norm_num) hmR.le
  obtain ⟨J,hJ,hradii⟩ := hn m (by omega) t hmt
  have h := dense_encounter_aggregate_cross D C side ht
    (L:=L) (c:=B*ξ^6) (by positivity) hK hJ hradii U ?_ ?_ ?_ hm1
  · convert h using 1
    unfold c
    ring
  · intro r hr
    have hPos : 0<r := (div_pos hK hmR).trans_le hr.1
    obtain ⟨hU,hBound,hV'⟩ := hVol r hr
    have H := infoGram_encounter_count D h hm1 hR hF hf₀
      (show 0<V*ξ^6 by positivity) hL ht htT hPos hupper hlow hJm hU hBound hV'
      (fun p hp => by
        obtain ⟨σ,_,H⟩ := hcross r hr p hp
        exact ⟨σ,fun z z' hz hz'=>⟨(H z z' hz hz').1,(H z z' hz hz').2.1⟩⟩)
    have he : tbCountSet (tbCentres R m) (U r) m = tbCountSet C (U r) m := by
      ext q
      rw [tbCountSet, tbCountSet, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hq, p, hp, h₁, h₂⟩
        obtain ⟨σ,_,H'⟩ := hcross r hr p hp
        have hr' := H' q.1 q.2 ((dist_comm _ _).le.trans (h₁.trans hwidth))
          ((dist_comm _ _).le.trans (h₂.trans hwidth))
        obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp hq
        exact ⟨Finset.mem_product.mpr ⟨hr'.2.2.2.2.1 h₃,hr'.2.2.2.2.2 h₄⟩,p,hp,h₁,h₂⟩
      · rintro ⟨hq,h⟩
        exact ⟨Finset.mem_product.mpr ⟨hC (Finset.mem_product.mp hq).1,hC (Finset.mem_product.mp hq).2⟩,h⟩
    rw [he] at H
    convert H using 1
    unfold B
    ring
  · intro r hr p hp
    obtain ⟨σ,hσ,H⟩ := hcross r hr p hp
    refine ⟨σ,hσ,fun q hq hq'=>?_⟩
    have H' := H q.1 q.2 ((dist_comm _ _).le.trans (hq.trans hwidth))
      ((dist_comm _ _).le.trans (hq'.trans hwidth))
    exact ⟨H'.2.1,H'.2.2.1⟩
  · intro r hr q hq
    obtain ⟨_,p,hp,h₁,h₂⟩ := Finset.mem_filter.mp hq
    obtain ⟨σ,_,H⟩ := hcross r hr p hp
    exact (H q.1 q.2 ((dist_comm _ _).le.trans (h₁.trans hwidth))
      ((dist_comm _ _).le.trans (h₂.trans hwidth))).2.2.2.1

theorem dense_cross_entry_lower {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (h : PathLossProfile T f)
    {R F f₀ V L K U₀ : ℝ} (hR : 0 ≤ R) (hF : 0<F) (hf₀ : 0<f₀)
    (hV : 0<V) (hL : 0<L) (hK : 0<K) (hU₀ : 0<U₀)
    (hupper : ∀ q ∈ closedBall (0:Phase) (2*R+5), f 0 q ≤ F)
    (hlow : ∀ q ∈ closedBall (0:Phase) (2*R+5), f₀ ≤ f 0 q) :
    ∃ c : ℝ, 0<c ∧ ∃ n : ℕ, ∀ m ≥ n, ∀ (t ξ : ℝ),
      0<t → t ≤ T → 0<ξ → (m:ℝ)^(-(1/2:ℝ)) ≤ t →
      AEStronglyMeasurable (fun p : Phase × Phase =>
        J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) →
      ∀ (U : ℝ→Set (Phase × Phase)) (side : Phase→Bool),
      (∀ r ∈ Icc (K/m) (U₀*t), MeasurableSet (U r) ∧
        (∀ p∈U r, ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) ∧
        ENNReal.ofReal ((V*ξ^6)*(t*r^2))  ≤  ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (U r)) →
      (∀ r ∈ Icc (K/m) (U₀*t), ∀ p ∈ U r, ∃ σ ∈ Icc 0 t,
        ∀ z z' : Phase, dist z p.1 ≤ 2/(m:ℝ) → dist z' p.2 ≤ 2/(m:ℝ) →
          L/(64*r)  ≤  J_kernel (pulledBackKernel 2 f D.Φ) t z z' ∧
          (∀ s ∈ Icc 0 t, (r+|s-σ|)/4 ≤ ‖(D.Φ s 0 z).1-(D.Φ s 0 z').1‖) ∧
          ‖(D.Φ σ 0 z).1-(D.Φ σ 0 z').1‖ ≤ 2*r ∧ side z ≠ side z') →
      c*t*ξ^6*Real.log m  ≤ 
        ∑ q ∈ ((tbCentres R m) ×ˢ (tbCentres R m)).filter (fun p=>side p.1 ≠ side p.2),
          (tbEntry D m t q.1 q.2)^2 := by
  obtain ⟨c,hc,n,H⟩ := dense_retained_cross_entry_lower D h hR hF hf₀ hV hL hK hU₀ hupper hlow
  refine ⟨c,hc,n,?_⟩
  intro m hm t ξ ht htT hξ hmt hJm U side hU hGeom
  apply H m hm t ξ ht htT hξ hmt hJm U side (tbCentres R m) (fun _ h=>h) hU
  intro r hr p hp
  obtain ⟨σ,hσ,hs⟩ := hGeom r hr p hp
  refine ⟨σ,hσ,?_⟩
  intro z z' hz hz'
  obtain ⟨a,b,c,d⟩ := hs z z' hz hz'
  exact ⟨a,b,c,d,id,id⟩

end RieszChaos.ProofsB
