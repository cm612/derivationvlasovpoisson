module
public import ChaosF.Section7.Proofs.ArrTubeRequest
public import ChaosF.Section7.Proofs.TasmBase
public import ChaosF.Section7.Proofs.StgSrcF
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- A single finite family covers the entire averaging interval;
each member obeys the path-dependent window condition, with only a
logarithmic number of windows for a retained launch speed. -/
theorem w1_near_windows {N : ℕ} (F : Pred) (s : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (w : Phase) (hw : ‖w.2‖≤logScale N^2) :
    ∃ K : ℕ,(K:ℝ)≤3*logScale N^2 ∧ ∃ W : Fin K→arr_Window,
      (∀ k,(W k).w=w ∧ (W k).Valid F N) ∧
      ∀ t∈Icc F.α F.θ,∃ k,t∈Icc (W k).l (W k).r := by
  have hL : 1≤logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hτ : 0<scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL
  let h := scTau N/(1+logScale N^2)
  let K := ⌊1+logScale N^2⌋₊+1
  have hh : 0<h := div_pos hτ (by positivity)
  have hK : (K:ℝ)≤3*logScale N^2 := by
    have h₁ := Nat.floor_le (show 0≤1+logScale N^2 by positivity)
    unfold K
    push_cast
    linarith
  let t₁ := fun k : ℕ=>min (F.α+k*h) F.θ
  let t₂ := fun k : ℕ=>min (F.α+k*h+h) F.θ
  have hτh : h*(1+logScale N^2)=scTau N := by unfold h; field_simp
  let W : Fin K→arr_Window := fun k=>⟨w,t₁ k,t₂ k⟩
  refine ⟨K,hK,W,?_ ,?_⟩
  · intro k
    refine ⟨rfl,?_⟩
    change F.α≤t₁ k ∧ t₁ k≤t₂ k ∧ t₂ k≤F.θ ∧ (t₂ k-t₁ k)*(1+‖w.2‖)≤scTau N
    have hk₀ : 0≤(k:ℝ)*h := by positivity
    have h₁ : t₂ k≤t₁ k+h := sts_min_add_le _ _ _ hh.le
    have h₂ : t₁ k≤t₂ k := min_le_min (by linarith) le_rfl
    refine ⟨le_min (by linarith) hF.ok.order,h₂,min_le_right _ _,?_⟩
    exact (mul_le_mul (by linarith : t₂ k-t₁ k≤h) (by linarith : 1+‖w.2‖≤1+logScale N^2)
      (by positivity) hh.le).trans_eq hτh
  · intro t ht
    have htτ : t-F.α≤scTau N := by linarith [ht.2,hF.ok.length]
    have hxτ : (t-F.α)/h≤1+logScale N^2 := by rw [div_le_iff₀ hh]; nlinarith only [htτ,hτh]
    have hx₀ : 0≤(t-F.α)/h := div_nonneg (sub_nonneg.mpr ht.1) hh.le
    have hkK : ⌊(t-F.α)/h⌋₊<K := by
      unfold K
      exact Nat.lt_succ_of_le (Nat.floor_mono hxτ)
    refine ⟨⟨⌊(t-F.α)/h⌋₊,hkK⟩,?_⟩
    change t∈Icc (t₁ ⌊(t-F.α)/h⌋₊) (t₂ ⌊(t-F.α)/h⌋₊)
    have hf₁ := Nat.floor_le hx₀
    have hf₂ := Nat.lt_floor_add_one ((t-F.α)/h)
    have hk₁ : (⌊(t-F.α)/h⌋₊:ℝ)*h≤t-F.α := by
      have H := mul_le_mul_of_nonneg_right hf₁ hh.le
      rwa [div_mul_cancel₀ _ hh.ne'] at H
    have hk₂ : t-F.α<((⌊(t-F.α)/h⌋₊:ℝ)+1)*h := by
      have H := mul_lt_mul_of_pos_right hf₂ hh
      rwa [div_mul_cancel₀ _ hh.ne'] at H
    exact ⟨(min_le_left _ _).trans (by linarith),le_min (by linarith) ht.2⟩

end ChaosF.Proofs
