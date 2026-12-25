module
public import ChaosF.Section4.Proofs.ContactFreeTube

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- A time window no longer than one grid step can meet at most three
closed grid intervals (the endpoints may meet neighbouring intervals). -/
theorem contact_grid_window_card {ι : Type*} (S : Finset ι) (j : ι→ℕ) (t : ι→ℝ)
    (h a u : ℝ) (hh : 0<h) (ha : a≤h)
    (hstep : ∀ k∈S,(j k:ℝ)*h≤t k ∧ t k≤((j k:ℝ)+1)*h)
    (hwin : ∀ k∈S,t k∈Icc u (u+a)) : (S.image j).card≤3 := by
  by_cases hs : (S.image j).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty]; omega
  let m := (S.image j).min' hs
  have hm : m∈S.image j := Finset.min'_mem _ _
  obtain ⟨k₀,hk₀,hj₀⟩ := Finset.mem_image.mp hm
  have hsub : S.image j⊆Finset.Icc m (m+2) := by
    intro l hl
    have hml : m≤l := Finset.min'_le _ _ hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    have h1 := (hstep k hk).1
    have h2 := (hstep k₀ hk₀).2
    have ht1 := (hwin k hk).2
    have ht2 := (hwin k₀ hk₀).1
    rw [hj₀] at h2
    have hle : (j k:ℝ)*h≤((m:ℝ)+2)*h := by linarith
    have hle' := (le_of_mul_le_mul_right hle hh)
    exact Finset.mem_Icc.mpr ⟨hml,by exact_mod_cast hle'⟩
  exact (Finset.card_le_card hsub).trans (by simp; omega)

/-- Count marked contacts from separate inner steps by fibres of the
step index, with a factor of three for the grid overlap. -/
theorem contact_grid_window_bound {ι : Type*} (S : Finset ι) (j : ι→ℕ) (t : ι→ℝ)
    (h a u M : ℝ) (hh : 0<h) (ha : a≤h) (hM : 0≤M)
    (hstep : ∀ k∈S,(j k:ℝ)*h≤t k ∧ t k≤((j k:ℝ)+1)*h)
    (hwin : ∀ k∈S,t k∈Icc u (u+a))
    (hfiber : ∀ l∈S.image j,((S.filter (fun k=>j k=l)).card:ℝ)≤M) : (S.card:ℝ)≤3*M := by
  have hc := contact_grid_window_card S j t h a u hh ha hstep hwin
  have he : (S.card:ℝ)=∑ l∈S.image j,((S.filter (fun k=>j k=l)).card:ℝ) := by
    simp_rw [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one]
    rw [←Finset.sum_fiberwise_of_maps_to (s:=S) (t:=S.image j) (g:=j)
      (fun k hk=>Finset.mem_image.mpr ⟨k,hk,rfl⟩) (fun _=>(1:ℝ))]
  calc
    _ = _ := he
    _ ≤ ∑ _l∈S.image j,M := Finset.sum_le_sum hfiber
    _ = ((S.image j).card:ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM

end ChaosF.Proofs
