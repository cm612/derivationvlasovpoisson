module
public import ChaosF.Section6.Proofs.CurrentRootBallEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Deterministic transfer from sampled centre tests to all Euclidean
balls. Only the edges incident to the chosen centre are charged
separately, not all edges of its component. -/
theorem current_ball_transfer_on_receivers {N : ℕ} (X : Fin N→ℝ→Pos)
    (S Y : Finset ℝ) (a b d V r₀ : ℝ) (hd : 0≤d) (hV : 0≤V) (hr₀ : 0<r₀)
    (hS : ∀ t∈S,t∈Icc a b)
    (hcover : ∀ t∈Icc a b,∃ u∈S,|t-u|≤d)
    (hY : ∀ y≥r₀, y≤1→∃ z∈Y,2*y+2*V*d≤z ∧ z≤4*y)
    (A : Finset (Fin N×Fin N)) (m : ℕ)
    (hmod : ∀ e∈A,∀ t∈Icc a b,∀ u∈Icc a b,‖X e.1 t-X e.1 u‖≤V*|t-u|)
    (hinc : ∀ i,(A.filter (fun e=>i∈coefPairSupport e)).card≤m)
    (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (hgrid : ∀ u∈S,∀ z∈Y,∀ k,∀ B⊆A,
      (∀ e∈B,e.1≠k ∧ e.2≠k ∧ ‖X k u-X e.1 u‖≤z)→
      (B.card:ℝ)≤D*z^3+E) :
    ∀ t∈Icc a b,∀ y≥r₀,y≤1→∀ x : Pos,
      ((A.filter (fun e=>‖X e.1 t-x‖≤y)).card:ℝ)≤64*D*y^3+E+m := by
  intro t ht y hy hy₁ x
  let B := A.filter (fun e=>‖X e.1 t-x‖≤y)
  have hy₀ := hr₀.le.trans hy
  by_cases hB : B.Nonempty
  swap
  · have hzero : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    change (B.card:ℝ)≤_
    rw [hzero,Finset.card_empty,Nat.cast_zero]
    positivity
  obtain ⟨e₀,he₀⟩ := hB
  let k := e₀.1
  have hkt : ‖X k t-x‖≤y := (Finset.mem_filter.mp he₀).2
  let U := B.filter (fun e=>k∉coefPairSupport e)
  let W := B.filter (fun e=>k∈coefPairSupport e)
  have hUW : U.card+W.card=B.card := by
    unfold U W
    simpa only [add_comm] using (Finset.card_filter_add_card_filter_not (s:=B) (fun e=>k∈coefPairSupport e))
  have hW : W.card≤m := (Finset.card_le_card (show W⊆A.filter (fun e=>k∈coefPairSupport e) from
    fun e he=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)).trans (hinc k)
  obtain ⟨u,hu,hdu⟩ := hcover t ht
  obtain ⟨z,hz,hz₁,hz₂⟩ := hY y hy hy₁
  have hU := hgrid u hu z hz k U ((filter_subset _ B).trans (filter_subset _ A))
    (fun e he=>by
      have hne : k∉coefPairSupport e := (mem_filter.mp he).2
      have heB := (mem_filter.mp he).1
      refine ⟨fun h=>hne (by simp [coefPairSupport,h]),fun h=>hne (by simp [coefPairSupport,h]),?_⟩
      have heT : ‖X e.1 t-x‖≤y := (mem_filter.mp heB).2
      have hT : ‖X k t-X e.1 t‖≤2*y := by
        rw [show X k t-X e.1 t=(X k t-x)-(X e.1 t-x) by abel]
        exact (norm_sub_le _ _).trans (by linarith [hkt,heT])
      have hvk := (hmod e₀ ((mem_filter.mp he₀).1) t ht u (hS u hu)).trans (mul_le_mul_of_nonneg_left hdu hV)
      have hve := (hmod e ((mem_filter.mp heB).1) t ht u (hS u hu)).trans (mul_le_mul_of_nonneg_left hdu hV)
      rw [show X k u-X e.1 u=(X k u-X k t)+(X k t-X e.1 t)+(X e.1 t-X e.1 u) by abel]
      exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add (by rwa [norm_sub_rev]) hT)) hve).trans (by linarith)))
  have hz₀ : 0≤z := (by positivity : 0≤2*y+2*V*d).trans hz₁
  have hz3 : D*z^3≤64*D*y^3 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hz₂ 3) hD).trans_eq (by ring)
  change (B.card:ℝ)≤_
  have heq : (B.card:ℝ)=(U.card:ℝ)+(W.card:ℝ) := by exact_mod_cast hUW.symm
  rw [heq]
  have hWr : (W.card:ℝ)≤m := by exact_mod_cast hW
  linarith

end ChaosF.Proofs
