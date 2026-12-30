module
public import RieszChaos.ProofsB.InfoData.VariantBackgroundSeries

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

theorem w1_variant_background_series_uniform (M : ℕ) (hM : 6≤M)
    (m ell : ℕ → ℕ) (a C : ℕ → ℝ)
    (h : ∀ j,Fin (ell j) → Phase → ℝ)
    (hm : ∀ j,2≤m j) (ha : ∀ j,0<a j)
    (hsmall : ∀ j,a j≤(m j:ℝ)^(-(M+25:ℝ)))
    (hC : ∀ r,0≤C r)
    (hr : ∀ j i,ContDiff ℝ (M+10:ℕ) (h j i))
    (hb : ∀ j r,r≤M+10→∀ z,∑ i,‖iteratedFDeriv ℝ r (h j i) z‖≤C r*(m j:ℝ)^(3+r))
    (hsum : ∀ r≤M+10,Summable (fun j=>a j*(C r*(m j:ℝ)^(3+r)))) :
    let C' (r : ℕ) := C r+∑' j,a j*(C r*(m j:ℝ)^(3+r))
    (∀ r,0≤C' r) ∧
    ∀ j : ℕ,∀ p : ∀ k : {k : ℕ // k≠j},ParameterSpace (ell k.1),
      (∀ k i,|p k i|≤a k.1)→
      W1PerturbInput M (m j) (ell j) (a j) C'
        (fun z=>∑' k : {k : ℕ // k≠j},∑ i,p k i*h k.1 i z) (h j) := by
  let v (r j : ℕ) := a j*(C r*(m j:ℝ)^(3+r))
  have hv (r j : ℕ) : 0≤v r j := by unfold v; exact mul_nonneg (ha j).le (mul_nonneg (hC r) (by positivity))
  let C' (r : ℕ) := C r+∑' j,v r j
  have hC' (r : ℕ) : 0≤C' r := add_nonneg (hC r) (tsum_nonneg (fun j=>hv r j))
  refine ⟨hC',?_⟩
  intro j p hp
  let I := {k : ℕ // k≠j}
  let G (k : I) (z : Phase) := ∑ i,p k i*h k.1 i z
  have hG (k : I) : ContDiff ℝ (M+10:ℕ) (G k) :=
    ContDiff.sum (fun i _=>contDiff_const.mul (hr k.1 i))
  have hvsub (r : ℕ) (hr' : (r:ℕ∞)≤(M+10:ℕ)) : Summable (fun k : I=>v r k.1) :=
    (hsum r (by exact_mod_cast hr')).subtype _
  have hGb (r : ℕ) (k : I) (z : Phase) (hr' : (r:ℕ∞)≤(M+10:ℕ)) : ‖iteratedFDeriv ℝ r (G k) z‖≤v r k.1 :=
    (w1_variant_background_block_bound (h k.1) (hr k.1) (p k) (a k.1) (ha k.1).le (hp k)
      r (by exact_mod_cast hr') z).trans (mul_le_mul_of_nonneg_left (hb k.1 r (by exact_mod_cast hr') z) (ha k.1).le)
  have hB := contDiff_tsum hG hvsub hGb
  have hBB (r : ℕ) (hr' : r≤M+10) (z : Phase) :
      ‖iteratedFDeriv ℝ r (fun z=>∑' k : I,G k z) z‖≤C' r := by
    have hr'' : (r:ℕ∞)≤(M+10:ℕ) := by exact_mod_cast hr'
    rw [iteratedFDeriv_tsum_apply hG hvsub hGb hr'' z]
    have hsum' : Summable (fun k : I=>‖iteratedFDeriv ℝ r (G k) z‖) :=
      .of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>hGb r k z hr'') (hvsub r hr'')
    calc
      _≤∑' k : I,‖iteratedFDeriv ℝ r (G k) z‖ := norm_tsum_le_tsum_norm hsum'
      _≤∑' k : I,v r k.1 := hsum'.tsum_le_tsum (fun k=>hGb r k z hr'') (hvsub r hr'')
      _≤∑' k : ℕ,v r k := by
        exact (hsum r hr').tsum_subtype_le (v r) {k : ℕ | k ≠ j} (fun k=>hv r k)
      _≤C' r := by unfold C'; linarith [hC r]
  refine ⟨hM,hm j,ha j,hsmall j,hC',hB,hr j,hBB,?_⟩
  intro r hr' z
  refine (hb j r hr' z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_add_of_nonneg_right (tsum_nonneg (fun k=>hv r k))


end RieszChaos.ProofsB
