module

public import ChaosF.Section9.Proofs.LngBCompareSplit
public import ChaosF.Section9.Proofs.LngBCompareGroup
public import ChaosF.Section9.Proofs.LngBCompareScale
public import ChaosF.Section9.Proofs.LngBExtSplit
public import ChaosF.Section9.Proofs.TubeCounts

/-! # The same-group contribution of an unentered long-interval label -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

lemma lngB_compare_inside_cont {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hz : E.Solution Z) (G : Finset (Fin N)) :
    Continuous (fun u => lngB_compare_inside E (Z u) G) := by
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hz.2 t).continuousAt
  have hmark (i : Fin N) : Continuous (fun t => Z t i) := (continuous_apply i).comp hZ
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  unfold lngB_compare_inside
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
  have hij := (Finset.mem_filter.mp hj).2.ne
  have hX : Continuous (fun t => (Z t i).1 - (Z t j).1) := (hmark i).fst.sub (hmark j).fst
  have hV : Continuous (fun t => (Z t i).2 - (Z t j).2) := (hmark i).snd.sub (hmark j).snd
  have hk : Continuous (fun t => E.K N ((Z t i).1 - (Z t j).1)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (coreForce_contAt hζ.smooth.continuousOn hε
      (sub_ne_zero.mpr (hz.1 t i j hij))).comp (f := fun t => (Z t i).1 - (Z t j).1) hX.continuousAt
  exact (continuous_const.mul hk.norm).mul (continuous_const.inf' (hX.norm.add hV.norm))

theorem lngB_compare_long_inside (P : Pm) (hC : 0 < P.C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (T pad Cf cf : ℝ) (r : RunConst) (E : Env)
      (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
      Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
      ∀ H : Entries N, IsHistory D H → ∀ i, i ∉ before D H H.len →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ D.tf →
        (∫ u in a..b, lngB_compare_inside E (D.γ u) (grp D i)) ≤
          (N : ℝ) ^ (-(1 / 100 : ℝ)) * scBigH N := by
  obtain ⟨C, hC', Ng, hgroup⟩ := lngB_compare_group P.m₀
  obtain ⟨Ns, hscale⟩ := lngB_compare_scale P hC C hC'
  obtain ⟨Nt, hsmall⟩ := tube_xT_small (1 / 2) (by norm_num)
  refine ⟨Ng + Ns + Nt, ?_⟩
  intro N hN₀ hN T pad Cf cf r E R Z te g D ho hR H hH i hi a b ha hab hb
  have ht : D.tf ∈ Icc 0 (2 * sc xT N) := hR.physical.range
  have htf₁ : D.tf ≤ 1 := by linarith [ht.2, hsmall N (by omega : Nt ≤ N)]
  have hicur : i ∉ cur D H D.tf := by
    intro himem
    apply hi
    simp only [cur, before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range, min_self] at himem ⊢
    rcases himem with himem | ⟨j, ⟨hj, _⟩, hji⟩
    · exact Or.inl himem
    · exact Or.inr ⟨j, hj, hji⟩
  have hiO : i ∉ D.O := fun h => hi (Finset.mem_union_left _ h)
  have hcard := hR.launch.size i hiO
  have hentry := (lngB_entry_of_not_mem_cur D H ⟨ht.1, le_rfl⟩ hicur).le
  have hg := hgroup N (by omega) hN T pad Cf cf r E R Z te g D ho P hR htf₁ H hH i hentry hcard
  have hs := hscale N (by omega) hN E.β ho.good.beta D.tf ht _ hcard
  have hγ : D.γ = fun u => Z (D.t₀ + u) := by rw [ho.eq]; rfl
  have hi' : IntervalIntegrable (fun u => lngB_compare_inside E (D.γ u) (grp D i)) volume 0 D.tf := by
    rw [hγ]
    exact ((lngB_compare_inside_cont hN E ho.good.cut Z ho.sol (grp D i)).comp
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_interval ha hab hb (Filter.Eventually.of_forall ?_) hi').trans
    (hg.trans hs)
  intro u
  unfold lngB_compare_inside
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => lngB_compare_nonneg E _ j l

end ChaosF.Proofs
