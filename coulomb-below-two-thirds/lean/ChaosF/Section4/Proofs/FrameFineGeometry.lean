module
public import ChaosF.Section4.Proofs.FrameFinePartition

@[expose] public section
namespace ChaosF.Proofs

/-- Geometry of a clipped interval on an arbitrary positive grid. -/
theorem frame_fine_interval (l te : ℝ) (hl : 0<l) (hte : 0≤te) (j : ℕ) (hj : j<⌈te/l⌉₊) :
    let a := (j:ℝ)*l
    let d := min (((j+1:ℕ):ℝ)*l) te
    0≤a ∧ a≤d ∧ d≤te ∧ d-a≤l := by
  intro a d
  have hj' : (j:ℝ)<te/l := Nat.lt_ceil.mp hj
  have hlt : a<te := (lt_div_iff₀ hl).mp hj'
  have h₁ : a≤((j+1:ℕ):ℝ)*l := by unfold a; push_cast; nlinarith
  refine ⟨by unfold a; positivity,le_min h₁ hlt.le,min_le_right _ _,?_⟩
  have h := min_le_left (((j+1:ℕ):ℝ)*l) te
  dsimp [a,d] at *
  push_cast at h ⊢
  linarith

/-- Endpoints of the fine step lie in the parent interval. -/
theorem frame_fine_nested (l L te : ℝ) (k : ℕ) (hl : 0<l) (hk : 0<k) (hL : L=(k:ℝ)*l)
    (j : ℕ) :
    ((j/k:ℕ):ℝ)*L≤(j:ℝ)*l ∧
    min (((j+1:ℕ):ℝ)*l) te≤min ((((j/k)+1:ℕ):ℝ)*L) te := by
  have ha : (j/k)*k≤j := Nat.div_mul_le_self j k
  have hb : j+1≤((j/k)+1)*k := by
    have h := Nat.mod_add_div j k
    rw [Nat.mul_comm k (j/k)] at h
    have hm := Nat.mod_lt j hk
    rw [Nat.add_mul,one_mul]
    omega
  rw [hL,←mul_assoc,←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hl.le,
    min_le_min_right _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hl.le)⟩

theorem frame_fine_first_index (l L te : ℝ) (k : ℕ) (hl : 0<l) (hk : 0<k) (hL : L=(k:ℝ)*l)
    (j : ℕ) (hj : j<⌈te/L⌉₊) : j*k<⌈te/l⌉₊ := by
  have hL' : 0<L := by rw [hL]; positivity
  have hj' : (j:ℝ)*L<te := (lt_div_iff₀ hL').mp (Nat.lt_ceil.mp hj)
  apply Nat.lt_ceil.mpr
  apply (lt_div_iff₀ hl).mpr
  rw [hL,←mul_assoc] at hj'
  exact_mod_cast hj'

/-- Local index inside a consecutive group. -/
theorem frame_fine_local_index (n k g : ℕ) (hk : 0<k) (i : ℕ) (hi : i<min k (n-g*k)) :
    g*k+i<n ∧ (g*k+i)/k=g := by
  have hik : i<k := hi.trans_le (min_le_left _ _)
  have hin : i<n-g*k := hi.trans_le (min_le_right _ _)
  refine ⟨by omega,?_⟩
  rw [Nat.mul_comm g k,Nat.mul_add_div hk,Nat.div_eq_of_lt hik]
  simp

/-- The clipped start of the first fine interval equals the
parent start, and the clipped end of the last equals the parent end. -/
theorem frame_fine_clipped_group (l L te : ℝ) (k g : ℕ) (hl : 0<l) (hk : 0<k)
    (hL : L=(k:ℝ)*l) (hg : g<⌈te/L⌉₊) :
    min (((g*k:ℕ):ℝ)*l) te=(g:ℝ)*L ∧
    min ((((g*k+min k (⌈te/l⌉₊-g*k)):ℕ):ℝ)*l) te=min (((g+1:ℕ):ℝ)*L) te := by
  have hL' : 0<L := by rw [hL]; positivity
  have hgn : (g:ℝ)*L<te := (lt_div_iff₀ hL').mp (Nat.lt_ceil.mp hg)
  have hi := frame_fine_first_index l L te k hl hk hL g hg
  have hcast : ((g*k:ℕ):ℝ)*l=(g:ℝ)*L := by rw [hL]; push_cast; ring
  refine ⟨by rw [hcast,min_eq_left hgn.le],?_⟩
  have hend : g*k+min k (⌈te/l⌉₊-g*k)=min ((g+1)*k) ⌈te/l⌉₊ := by
    rw [Nat.add_mul,one_mul]
    omega
  have hN : te≤(⌈te/l⌉₊:ℝ)*l := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  rw [hend]
  by_cases hh : (g+1)*k≤⌈te/l⌉₊
  · rw [min_eq_left hh,hL,Nat.cast_mul,mul_assoc]
  · have hh' : ⌈te/l⌉₊≤(g+1)*k := (lt_of_not_ge hh).le
    rw [min_eq_right hh',min_eq_right hN,hL]
    have hz : te≤(((g+1:ℕ):ℝ)*(k:ℝ))*l :=
      hN.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh') hl.le)
    exact (min_eq_right (by rwa [mul_assoc] at hz)).symm

end ChaosF.Proofs
