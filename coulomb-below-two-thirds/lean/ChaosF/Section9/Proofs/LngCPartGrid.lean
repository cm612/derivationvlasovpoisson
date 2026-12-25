module

public import ChaosF.Section9.Proofs.LngCPartRows
public import ChaosF.Section9.Proofs.LngCPartChoice

/-! # Fixed finite grids of exponents for regular partners -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc ep)
open S9 Set Classical

noncomputable def lngC_part_δ : ℝ := eta/1000

lemma lngC_part_δ_pos : 0 < lngC_part_δ := by norm_num [lngC_part_δ, eta]

lemma lngC_part_grid (a b d : ℝ) (hd : 0 < d) :
    ∃ S : Finset ℝ, (∀ y ∈ S, y ∈ Icc a b) ∧ ∀ x ∈ Icc a b, ∃ y ∈ S, x ≤ y ∧ y ≤ x+d := by
  let g := fun k : ℕ => min b (a + k * d)
  let m := ⌈(b-a)/d⌉₊
  refine ⟨((Finset.range (m+1)).image g).filter (· ∈ Icc a b),
    fun _ hy => (Finset.mem_filter.mp hy).2, ?_⟩
  intro x hx
  let k := ⌈(x-a)/d⌉₊
  have hkm : k ≤ m := Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right hx.2 a) hd.le)
  have h₁ : x-a ≤ k*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have h₂ : (k:ℝ) * d < x-a + d := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hx.1) hd.le)) hd
    rwa [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at hh
  have h₃ : x ≤ g k := le_min hx.2 (by linarith)
  have h₄ : g k ≤ b := min_le_left _ _
  refine ⟨g k, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr (by omega), rfl⟩, hx.1.trans h₃, h₄⟩, h₃, ?_⟩
  exact (min_le_right _ _).trans (by linarith)

def lngC_PartDirect (a b M x j : ℝ) : Prop :=
  0 ≤ j ∧ j ≤ max (b-a) 0 ∧ j+x+eta ≤ M ∧
  1+3*xT-2*b+2*(max (b-a) 0-j)-3*x+eta ≤ M

def lngC_PartSlab (a b M x ρ ξ z : ℝ) : Prop :=
  eta ≤ ξ ∧ max (a-b) 0+eta ≤ ξ ∧ 1+3*xT-2*b-M-3*x+2*eta ≤ 2*ξ ∧
  ξ+x+max (b-a) 0+eta ≤ M ∧ b+ξ+eta ≤ -xb+xT ∧ max (b-a) 0+eta ≤ z ∧
  1+3*xT-2*b-M-3*x+eta ≤ z ∧ z+x+eta ≤ min a b ∧
  1+3*xT-4*a+ep-2*M+2*z+ρ+eta ≤ 0

theorem lngC_part_regimes {a b M v ρ : ℝ} (r : lngC_PartRow a b M v ρ)
    (G : Finset ℝ) (hG : ∀ x ∈ G, x ∈ Icc 0 v) :
    ∃ Z : Finset ℝ, (∀ ξ ∈ Z, 0 < ξ) ∧ ∀ x ∈ G,
      (∃ j, lngC_PartDirect a b M x j) ∨ ∃ ξ ∈ Z, ∃ z, lngC_PartSlab a b M x ρ ξ z := by
  have hη : 0 < eta := by norm_num [eta]
  have h (x : ℝ) (hx : x ∈ G) : ∃ ξ, 0 < ξ ∧ ((∃ j, lngC_PartDirect a b M x j) ∨
      ∃ z, lngC_PartSlab a b M x ρ ξ z) := by
    have hm : x+20*eta ≤ M := by linarith only [(hG _ hx).2, r.speed.2.2, hη]
    rcases lngC_part_choice hη (hG _ hx).1 rfl rfl r.power.2 hm r.direct r.slab r.gap
        r.separation r.mesh r.mean (Or.inr r.positive) r.core r.narrow with hj | ⟨ξ,z,hξ⟩
    · exact ⟨eta,hη,Or.inl hj⟩
    · exact ⟨ξ,hη.trans_le hξ.1,Or.inr ⟨z,hξ⟩⟩
  choose! ξ hpos hcase using h
  refine ⟨G.image ξ, ?_, ?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact hpos x hx
  · intro x hx
    exact (hcase x hx).imp_right (fun h => ⟨ξ x,Finset.mem_image_of_mem _ hx,h⟩)

end ChaosF.Proofs
