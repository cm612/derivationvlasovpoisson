module
public import ChaosF.Section5.Proofs.CentralPairPrice

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_F1_mono {u v : ℝ} (hu : 0≤u) (huv : u≤v) : F1 u≤F1 v :=
  min_le_min huv (pow_le_pow_left₀ hu huv 3)

theorem central_F1_scale {c u : ℝ} (hc : 1≤c) (hu : 0≤u) :
    F1 (c*u)≤c^3*F1 u := by
  have hc0 : 0≤c := zero_le_one.trans hc
  unfold F1
  rw [mul_min_of_nonneg _ _ (pow_nonneg hc0 _)]
  apply le_min
  · exact (min_le_left _ _).trans (by
      have hp : c≤c^3 := by
        calc _ = c*1 := by ring
             _ ≤ c*c^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hc) hc0
             _ = _ := by ring
      exact mul_le_mul_of_nonneg_right hp hu)
  · exact (min_le_right _ _).trans_eq (by ring)

theorem central_F1_F0 {u v : ℝ} (hu : 0≤u) (hv : u≤v) :
    F1 u≤v*F0 u := by
  have hv0 := hu.trans hv
  unfold F1 F0
  by_cases h : u≤1
  · rw [min_eq_left h]
    apply (min_le_right _ _).trans
    have hh := mul_le_mul_of_nonneg_right hv (sq_nonneg u)
    nlinarith only [hh]
  · rw [min_eq_right (le_of_not_ge h)]
    apply (min_le_left _ _).trans
    exact (by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤v by linarith) hu])

theorem central_min_sum {ι : Type} (J : Finset ι) (f : ι→ℝ) (hf : ∀ i∈J,0≤f i) :
    min 1 (∑ i∈J,f i)≤∑ i∈J,min 1 (f i) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have hfi := hf i (mem_insert_self _ _)
    have hJ : 0≤∑ j∈J,f j := sum_nonneg fun j hj=>hf j (mem_insert_of_mem hj)
    have h := ih (fun j hj=>hf j (mem_insert_of_mem hj))
    by_cases h₁ : 1≤f i
    · rw [min_eq_left h₁]; exact (min_le_left _ _).trans (le_add_of_nonneg_right (sum_nonneg fun j hj=>le_min zero_le_one (hf j (mem_insert_of_mem hj))))
    by_cases h₂ : 1≤∑ j∈J,f j
    · exact (min_le_left _ _).trans (by rw [min_eq_left h₂] at h; linarith [le_min zero_le_one hfi])
    rw [min_eq_right (le_of_not_ge h₁),min_eq_right (le_of_not_ge h₂)] at *
    exact (min_le_right _ _).trans (add_le_add_right h _)

/-- Baseline and ball-cover prices for a small-impulse row. The
baseline cubic is priced by F0 of the actual row, not by N rows
at the maximal clipping threshold. -/
theorem central_cube_cover {ι : Type} (J : Finset ι) (v : ι→ℝ) (hv : ∀ i∈J,0≤v i)
    (K κ u : ℝ) (hK : 1≤K) (hκ : 0≤κ) (hu : 0≤u)
    (hcard : (J.card:ℝ)≤K) (hrow : u≤K*(κ+∑ i∈J,v i)) :
    F1 u≤2*K*κ*F0 u+(2*K^2)^3*(∑ i∈J,F1 (v i)) ∧
    min 1 u≤K*(κ+∑ i∈J,min 1 (v i)) := by
  have hK0 : 0≤K := zero_le_one.trans hK
  have hsum : 0≤∑ i∈J,v i := sum_nonneg hv
  have hF0 : 0≤F0 u := by unfold F0; positivity
  have hF1s : 0≤∑ i∈J,F1 (v i) := sum_nonneg fun i hi=>by unfold F1; positivity [hv i hi]
  refine ⟨?_,?_⟩
  · by_cases hsmall : u≤2*K*κ
    · exact (central_F1_F0 hu hsmall).trans (le_add_of_nonneg_right (by positivity))
    have hlarge : u≤2*K*∑ i∈J,v i := by nlinarith only [hrow,lt_of_not_ge hsmall]
    have hne : J.Nonempty := by
      by_contra h
      have he := not_nonempty_iff_eq_empty.mp h
      simp [he] at hlarge
      nlinarith only [hlarge,lt_of_not_ge hsmall,mul_nonneg (mul_nonneg (by norm_num : 0≤(2:ℝ)) hK0) hκ]
    obtain ⟨i,hi,hmax⟩ := exists_max_image J v hne
    have hs : ∑ j∈J,v j≤K*v i := by
      calc _ ≤ ∑ _j∈J,v i := sum_le_sum hmax
           _ = (J.card:ℝ)*v i := by simp
           _ ≤ _ := mul_le_mul_of_nonneg_right hcard (hv i hi)
    have hu' : u≤(2*K^2)*v i := hlarge.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0≤2*K)).trans_eq (by ring))
    have hK2 : 1≤2*K^2 := by nlinarith [one_le_pow₀ (n:=2) hK]
    have hF := (central_F1_mono hu hu').trans (central_F1_scale hK2 (hv i hi))
    have hsum' : F1 (v i)≤∑ j∈J,F1 (v j) := single_le_sum (f:=fun j=>F1 (v j)) (fun j hj=>by unfold F1; positivity [hv j hj]) hi
    exact (hF.trans (mul_le_mul_of_nonneg_left hsum' (by positivity))).trans (le_add_of_nonneg_left (by positivity))
  · have hmin : min 1 (κ+∑ i∈J,v i)≤κ+∑ i∈J,min 1 (v i) := by
      calc
        _ ≤ min 1 κ+min 1 (∑ i∈J,v i) := by
          by_cases h₁ : 1≤κ
          · rw [min_eq_left h₁]; exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hsum))
          by_cases h₂ : 1≤∑ i∈J,v i
          · rw [min_eq_left h₂]; exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one hκ))
          rw [min_eq_right (le_of_not_ge h₁),min_eq_right (le_of_not_ge h₂)]
          exact min_le_right _ _
        _ ≤ _ := add_le_add (min_le_right _ _) (central_min_sum J v hv)
    calc
      _ ≤ min 1 (K*(κ+∑ i∈J,v i)) := min_le_min le_rfl hrow
      _ ≤ K*min 1 (κ+∑ i∈J,v i) := by
        rw [mul_min_of_nonneg _ _ hK0]
        exact min_le_min (by simpa using hK) le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin hK0

end ChaosF.Proofs
