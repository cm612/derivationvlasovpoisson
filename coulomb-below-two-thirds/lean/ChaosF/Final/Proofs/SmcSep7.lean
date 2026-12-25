module

public import ChaosF.Final.Proofs.SmcSep2
public import ChaosF.Final.Proofs.SmcSep3
public import ChaosF.Setting.Law

/-! # Part F, `smc_sep_compl`: the covering of the complement of `smc_sep` by the bad events.

Off the bad events (no datum outside `goodInitial`, all initial speeds `<= p^2`, no likelihood excursion on `[0,T]`), a
close encounter on `[0,T]` is seen at a mesh point `s_k = k delta`, `delta = r/(2V)`, where it is `< 2r`, and there the
pair event `smc_Amesh` holds. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The speed bound on `[0,T]` (`V = p^2 + 8 N^2 T`). -/
noncomputable def smc_V (N : ℕ) (T : ℝ) : ℝ := likelihoodScale N ^ 2 + 8 * (N : ℝ) ^ 2 * T

/-- The number of mesh points: `K0 = floor(T/delta) + 1`, `delta = r/(2V)`. -/
noncomputable def smc_K0 (N : ℕ) (T : ℝ) : ℕ := ⌊T / (smc_r N / (2 * smc_V N T))⌋₊ + 1

/-- The mesh event for the pair `(i,j)` at the mesh point `k`: the pair is `<= 2r` apart, with likelihood `<= Cl p`. -/
def smc_Amesh (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (Cl T : ℝ) {N : ℕ} (i j : Fin N) (k : ℕ) : Set (Config N) :=
  {Z | i ≠ j ∧ Z ∈ goodInitial ζ β ∧
    ‖(particleFlow ζ β ((k : ℝ) * (smc_r N / (2 * smc_V N T))) Z i).1 -
      (particleFlow ζ β ((k : ℝ) * (smc_r N / (2 * smc_V N T))) Z j).1‖ ≤ 2 * smc_r N ∧
    |likelihood ζ β f ((k : ℝ) * (smc_r N / (2 * smc_V N T))) Z| ≤ Cl * likelihoodScale N}

/-- The mesh points lie in `[0,T]`. -/
lemma smc_mesh_mem (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) (k : ℕ) (hk : k ≤ ⌊T / δ⌋₊) :
    (k : ℝ) * δ ∈ Icc 0 T := by
  have h1 : (k : ℝ) ≤ T / δ := (Nat.le_floor_iff (div_nonneg hT hδ.le)).1 hk
  have h2 : (k : ℝ) * δ ≤ T := by
    have := mul_le_mul_of_nonneg_right h1 hδ.le
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le, h2⟩

/-- The covering: off the bad events, the complement of `smc_sep` lies in a mesh event. -/
theorem smc_sep_subset (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T : ℝ) (hT : 0 < T)
    (N : ℕ) (hN : 2 ≤ N) (f : ℝ → Phase → ℝ) (Cl : ℝ) :
    (smc_sep (N := N) ζ β T)ᶜ ⊆
      ((((goodInitial ζ β)ᶜ ∪ {Z : Config N | ∃ i, likelihoodScale N ^ 2 < ‖(Z i).2‖}) ∪
        likelihoodBad ζ β T Cl f) ∪
        ⋃ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (smc_K0 N T) : Finset (Fin N × Fin N × ℕ)),
          smc_Amesh ζ β f Cl T x.1 x.2.1 x.2.2) := by
  intro Z hZ
  by_cases hG : Z ∈ goodInitial ζ β
  swap
  · exact Or.inl (Or.inl (Or.inl hG))
  have hnsep : ∃ i j : Fin N, i ≠ j ∧ ∃ t ∈ Icc 0 T,
      ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ < smc_r N := by
    by_contra hc
    exact hZ ⟨hG, fun i j hij t ht => not_lt.1 (fun h => hc ⟨i, j, hij, t, ht, h⟩)⟩
  obtain ⟨i, j, hij, t, ht, hdt⟩ := hnsep
  by_cases hA1 : ∃ i, likelihoodScale N ^ 2 < ‖(Z i).2‖
  · exact Or.inl (Or.inl (Or.inr hA1))
  have hA1' : ∀ i, ‖(Z i).2‖ ≤ likelihoodScale N ^ 2 := fun i => not_lt.1 (fun h => hA1 ⟨i, h⟩)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hV : ∀ u ∈ Icc 0 T, ∀ i : Fin N, ‖(particleFlow ζ β u Z i).2‖ ≤ smc_V N T := by
    intro u hu i
    have h1 := smc_speed_global ζ hζ β hβ hN Z hG i u
    have h2 : |u| ≤ T := by rw [abs_of_nonneg hu.1]; exact hu.2
    have h3 : 8 * (N : ℝ) ^ 2 * |u| ≤ 8 * (N : ℝ) ^ 2 * T :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    unfold smc_V
    linarith [hA1' i]
  have hr : 0 < smc_r N := Real.exp_pos _
  have hV0 : 0 < smc_V N T := by
    unfold smc_V
    have : 0 < 8 * (N : ℝ) ^ 2 * T := mul_pos (mul_pos (by norm_num) (pow_pos hNpos 2)) hT
    nlinarith [sq_nonneg (likelihoodScale N)]
  have hL : 0 < 2 * smc_V N T := by linarith
  have hd : ∀ u ∈ Icc 0 T, ∀ w ∈ Icc 0 T,
      |(fun u => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖) u -
        (fun u => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖) w| ≤ (2 * smc_V N T) * |u - w| := by
    intro u hu w hw
    have := smc_dist_lip ζ β Z hG i j T (smc_V N T) (fun x hx => hV x hx i) (fun x hx => hV x hx j) u w hu hw
    rwa [Real.norm_eq_abs] at this
  obtain ⟨k, hk, hsk, hdk⟩ := smc_mesh T (smc_r N) (2 * smc_V N T) hT.le hr hL
    (fun u => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖) hd t ⟨ht.1, ht.2⟩ hdt
  by_cases hLB : ∃ t' ∈ Icc 0 T, Cl * likelihoodScale N < |likelihood ζ β f t' Z|
  · exact Or.inl (Or.inr hLB)
  have hLB' : ∀ t' ∈ Icc 0 T, |likelihood ζ β f t' Z| ≤ Cl * likelihoodScale N :=
    fun t' ht' => not_lt.1 (fun h => hLB ⟨t', ht', h⟩)
  have hlik := hLB' _ hsk
  refine Or.inr (Set.mem_iUnion₂.2 ⟨(i, j, k), ?_, ⟨hij, hG, hdk.le, hlik⟩⟩)
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
  unfold smc_K0
  omega

end ChaosF
