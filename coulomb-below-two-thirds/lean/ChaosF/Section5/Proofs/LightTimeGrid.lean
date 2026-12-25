module
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set Finset

/-- Polynomial temporal mesh on the entire nominal interval,
not merely its truncated portion. -/
noncomputable def lightTimeGrid (b h : ℝ) (m : ℕ) (j : Fin (m+1)) : ℝ :=
  b-h+h*(j.val:ℝ)/m

theorem light_time_grid_mem (b h : ℝ) (hh : 0 < h) (m : ℕ) (hm : 0 < m)
    (j : Fin (m+1)) : lightTimeGrid b h m j ∈ Icc (b-h) b := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hj : (j.val:ℝ) ≤ m := by exact_mod_cast (show j.val≤m by omega)
  unfold lightTimeGrid
  refine ⟨by linarith [show 0 ≤ h*(j.val:ℝ)/m by positivity],?_⟩
  have hbound : h*(j.val:ℝ)/m ≤ h := by
    apply (div_le_iff₀ hmR).2
    exact mul_le_mul_of_nonneg_left hj hh.le
  linarith

theorem light_time_grid_cover (b h : ℝ) (hh : 0 < h) (m : ℕ) (hm : 0 < m)
    (u : ℝ) (hu : u∈Icc (b-h) b) :
    ∃ j : Fin (m+1),|u-lightTimeGrid b h m j| ≤ h/m := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  let r := (u-(b-h))*m/h
  have hr0 : 0 ≤ r := by
    unfold r
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu.1) hmR.le) hh.le
  have hrm : r ≤ (m:ℝ) := by
    unfold r
    apply (div_le_iff₀ hh).2
    nlinarith [mul_le_mul_of_nonneg_right (show u-(b-h) ≤ h by linarith [hu.2]) hmR.le]
  let j := ⌊r⌋₊
  have hjr : (j:ℝ) ≤ r := Nat.floor_le hr0
  have hrj : r < (j:ℝ)+1 := Nat.lt_floor_add_one r
  have hjm : j ≤ m := by exact_mod_cast hjr.trans hrm
  let k : Fin (m+1) := ⟨j,by omega⟩
  have ht : lightTimeGrid b h m k ≤ u := by
    have he := mul_le_mul_of_nonneg_left hjr (show 0 ≤ h/(m:ℝ) by positivity)
    have hrEq : h/(m:ℝ)*r=u-(b-h) := by unfold r; field_simp
    rw [hrEq] at he
    unfold lightTimeGrid
    change b-h+h*(j:ℝ)/m ≤ u
    ring_nf at he ⊢
    linarith
  have hdist : u-lightTimeGrid b h m k ≤ h/m := by
    have he := mul_le_mul_of_nonneg_left hrj.le (show 0 ≤ h/(m:ℝ) by positivity)
    have hrEq : h/(m:ℝ)*r=u-(b-h) := by unfold r; field_simp
    rw [hrEq] at he
    unfold lightTimeGrid
    change u-(b-h+h*(j:ℝ)/m) ≤ h/m
    ring_nf at he ⊢
    linarith
  exact ⟨k,by rwa [abs_of_nonneg (sub_nonneg.mpr ht)]⟩

/-- Transfer a far-cover estimate at a fixed grid key to a
moving receiver. Both geometric displacement and field error
are charged explicitly. -/
theorem light_far_grid_transfer {Γ V W : Type*}
    [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    (pos : Γ→V) (M : Finset Γ) (field : Γ→W)
    (ρ e B err : ℝ) (hgrid : ∀ γ,(∀ j∈M,ρ < ‖pos γ-pos j‖)→‖field γ‖≤B)
    (x : V) (v : W) (γ : Γ) (hx : ‖x-pos γ‖≤e)
    (hv : ‖v-field γ‖≤err) (hfar : ∀ j∈M,ρ+e < ‖x-pos j‖) :
    ‖v‖≤B+err := by
  have h : ‖field γ‖≤B := by
    apply hgrid γ
    intro j hj
    have he : x-pos j=(x-pos γ)+(pos γ-pos j) := by abel
    have hd := hfar j hj
    rw [he] at hd
    have htriangle := norm_add_le (x-pos γ) (pos γ-pos j)
    linarith
  have he : v=(v-field γ)+field γ := by abel
  calc
    ‖v‖ = ‖(v-field γ)+field γ‖ := congrArg norm he
    _ ≤ ‖v-field γ‖+‖field γ‖ := norm_add_le _ _
    _ ≤ B+err := by linarith

end ChaosF.Proofs
