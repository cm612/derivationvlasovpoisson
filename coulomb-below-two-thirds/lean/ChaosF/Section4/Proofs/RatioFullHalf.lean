module
public import ChaosF.Section4.Proofs.RatioImprove

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- A pair-dependent exterior displacement bound, on every near pair.
This is the hypothesis used by the simultaneous first-exit argument. -/
def ratioExteriorAll {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) (S : Finset (Fin N)) (back : Bool) : Prop :=
  ∀ i∈S,∀ j∈S,i≠j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
    ∃ a₁ : ℝ, I.h^2*a₁≤powScale (-30) N*I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) ∧
    ∀ l∈({i,j}:Finset (Fin N)),∀ t∈Icc I.a I.b, ‖∫ u in I.from' back..t,(t-u)•
      (∑ k∈univ.erase l, charge N•outForce χ E.ζ (E.ε N) I.d ((Z u l).1-(Z u k).1) -
        RepulsiveChaos.E E.f u (I.ref E Z back u l).1)‖≤I.h^2*a₁

theorem ratio_small_coeff (Cl : ℝ) (ml : ℕ) :
    ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N →
      2*powScale (-30) N + 1792*logScale N*powScale (-9000) N +
      256*(Cl*logScale N^ml)*powScale (-9000) N < 1/2 := by
  obtain ⟨n₁,h₁⟩ := cap_small_power (30*eta) (1/32:ℝ) (by norm_num [eta]) (by norm_num)
  obtain ⟨n₂,h₂⟩ := RepulsiveChaos.polylog_le_rpow (4000*eta) 1792 (by norm_num [eta]) 1 (by norm_num)
  obtain ⟨n₃,h₃⟩ := RepulsiveChaos.polylog_le_rpow (4000*eta) (256*max Cl 0) (by norm_num [eta]) ml (by positivity)
  obtain ⟨n₄,h₄⟩ := cap_small_power (5000*eta) (1/16:ℝ) (by norm_num [eta]) (by norm_num)
  refine ⟨max n₁ (max n₂ (max n₃ n₄)),?_⟩
  intro N hN hN2
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : 0≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; linarith
  have hL' := h₂ N (by omega)
  have hCl := h₃ N (by omega)
  simp only [pow_one] at hL'
  have hpow : 0≤powScale (-9000) N := Real.rpow_nonneg hn.le _
  have hboth : (N:ℝ)^(4000*eta)*powScale (-9000) N≤1/16 := by
    unfold powScale
    rw [←Real.rpow_add hn]
    convert h₄ N (by omega) using 1 <;> ring
  have hfirst : powScale (-30) N≤1/32 := by
    unfold powScale
    convert h₁ N (by omega) using 1 <;> ring
  have hsecond : 1792*logScale N*powScale (-9000) N≤1/16 :=
    (mul_le_mul_of_nonneg_right hL' hpow).trans hboth
  have hthird : 256*(Cl*logScale N^ml)*powScale (-9000) N≤1/16 := by
    calc
      _ = (256*Cl*logScale N^ml)*powScale (-9000) N := by ring
      _ ≤ (256*max Cl 0*logScale N^ml)*powScale (-9000) N := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (pow_nonneg hL _)) hpow
      _ ≤ _ := (mul_le_mul_of_nonneg_right hCl hpow).trans hboth
  linarith

/-- Axiom-clean simultaneous half-bound under the precise global premise.
The manuscript requires this to pass from the conditional prefix estimate
to its pair-specific conclusion. -/
theorem ratio_full_half (pad Cf cf Cl : ℝ) (hCf : 0<Cf) (ml m₁ : ℕ) :
    ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Scales → ∀ E : Env,
      E.Good pad Cf cf → I.InTime E.T → ∀ Z : ℝ → Config N, E.Solution Z →
      ∀ χ : ℝ → ℝ, RadialCutoff χ → ∀ δ S, δ≤I.d/8 →
      I.IsContactList E Z δ (Cl*logScale N^ml) m₁ S → ∀ back,
      I.Prices E back (Cl*logScale N^ml) S (Z (I.from' back)) →
      ratioExteriorAll I E Z χ S back →
      ∀ t∈Icc I.a I.b, ratioHalf I E Z S back t := by
  obtain ⟨n₁,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨n₂,hcore⟩ := miss_core_small
  obtain ⟨n₃,hsm⟩ := ratio_small_coeff Cl ml
  refine ⟨max n₁ (max n₂ n₃),?_⟩
  intro N hN hN2 I hI E hE ht Z hZ χ hχ δ S hδ hlist back hp hall
  have he : 0<E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 hI
  have hed : E.ε N≤I.d/16 := hcore N (by omega) hN2 E.β hE.beta I hI
  have hnear := ratio_d_le_near I hN2 hI
  have hsmall := hsm N (by omega) hN2
  apply ratio_all_half I E Z hE ht hZ he S back
  intro t ht₁ hhalf i hi j hj hij hn
  obtain ⟨a₁,ha,hext⟩ := hall i hi j hj hij hn
  refine ratio_prefix_improves I E Z pad Cf cf hE ht hZ χ hχ he hd hh hed hnear hN2 S _ δ m₁ hlist hδ back t ht₁ hp hhalf ?_ hsmall i j hi hj hij hn a₁ ha ?_
  · intro l hl k hk
    obtain ⟨hd1,hd2⟩ := hdwell N (by omega) hN2 I hI E hE ht back _ _ (hp.speed l hl) (hp.speed k hk)
    exact ⟨hd1,hd2 t ht₁⟩
  · intro l hl
    exact hext l hl t ht₁
end ChaosF.Proofs
