module
public import RieszChaos.ProofsB.InfoData.VariantRetainedScales

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set Finset
open scoped Topology

/-- Summing the retained dyadic scales in the manuscript gives a
linear logarithmic gain before posterior comparison. Each retained
scale contributes at least c L^2 t r^(4-2 alpha); no logarithmic factor
is lost at a vanishing cutoff or at alpha=2. -/
theorem w1_variant_scale_log_sum (b B c₀ : ℝ) (hb : 0<b) (hB : 0<B) (hc₀ : 0<c₀) :
    ∃ c : ℝ,0<c ∧ ∀ (Cmesh Ccut : ℝ) (hmesh : 0<Cmesh) (hcut : 0<Ccut)
      (α ρ logm : ℕ→ℝ),
      (∀ N≥2,1<α N ∧ α N≤2) →
      (∀ N≥2,0≤ρ N ∧ ρ N≤(N:ℝ)^(-b)) →
      (∀ N≥2,2-α N≤B/Real.log (N:ℝ)) →
      (∀ᶠ N : ℕ in atTop,c₀*Real.log (N:ℝ)≤logm N) →
      ∀ j₀ : ℕ,∀ᶠ N : ℕ in atTop,∃ J : ℕ, j₀≤J ∧
      (∀ j∈Finset.Icc j₀ J,
          let r := Real.exp (-(j:ℝ)*Real.log 2)
          Cmesh*Real.exp (-logm N)≤r ∧ Ccut*ρ N≤r ∧
          (2-α N)*Real.log (1/r)≤1) ∧
      ∀ L t : ℝ,0≤t→
        c*L^2*t*Real.log (N:ℝ)≤∑ j∈Finset.Icc j₀ J,
          L^2*t*(Real.exp (-(j:ℝ)*Real.log 2))^(4-2*α N) := by
  obtain ⟨d,hd,H⟩ := w1_variant_retained_dyadic_scales b B c₀ hb hB hc₀
  refine ⟨d*Real.exp (-2),mul_pos hd (Real.exp_pos _),?_⟩
  intro Cmesh Ccut hmesh hcut α ρ logm hα hρ hαb hm j₀
  filter_upwards [H Cmesh Ccut hmesh hcut α ρ logm hα hρ hαb hm j₀] with N hN
  obtain ⟨J,hJ,hcount,hscales⟩ := hN
  refine ⟨J,hJ,fun j hj=>⟨(hscales j hj).1,(hscales j hj).2.1,(hscales j hj).2.2.1⟩,?_⟩
  intro L t ht
  have hcard : (d*Real.log (N:ℝ))≤((Finset.Icc j₀ J).card:ℝ) := by
    rw [Nat.card_Icc]
    convert hcount using 2
    omega
  have hpos : 0≤L^2*t*Real.exp (-2) := by positivity
  calc
    _ = (d*Real.log (N:ℝ))*(L^2*t*Real.exp (-2)) := by ring
    _ ≤ ((Finset.Icc j₀ J).card:ℝ)*(L^2*t*Real.exp (-2)) :=
      mul_le_mul_of_nonneg_right hcard hpos
    _ = ∑ j∈Finset.Icc j₀ J,L^2*t*Real.exp (-2) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (hscales j hj).2.2.2 (mul_nonneg (sq_nonneg _) ht)

end RieszChaos.ProofsB
