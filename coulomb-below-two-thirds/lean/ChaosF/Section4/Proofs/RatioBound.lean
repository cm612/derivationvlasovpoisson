module
public import ChaosF.Section4.Proofs.RatioFullHalf

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
/-- Exact pair-specific quantitative conclusion of S:ratio, assuming the
simultaneous half-bound already obtained, e.g. by `ratio_full_half`.
The frozen root statement does not currently include this input. -/
theorem ratio_bound_of_half (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (δ : ℝ) (S : Finset (Fin N)), δ ≤ I.d / 8 → I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S → ∀ back,
        I.Prices E back (Cl * logScale N ^ ml) S (Z (I.from' back)) →
        (∀ t∈Icc I.a I.b, ratioHalf I E Z S back t) →
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
        ∀ a₁ : ℝ, I.h ^ 2 * a₁ ≤ powScale (-30) N * I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) →
          (∀ l ∈ ({i, j} : Finset (Fin N)), ∀ t ∈ Icc I.a I.b, ‖∫ u in (I.from' back)..t, (t - u) • (∑ k ∈ Finset.univ.erase l, charge N • outForce χ E.ζ (E.ε N) I.d ((Z u l).1 - (Z u k).1) -
            RepulsiveChaos.E E.f u (I.ref E Z back u l).1)‖ ≤ I.h ^ 2 * a₁) →
          let z := Z (I.from' back) i
          let z' := Z (I.from' back) j
          (∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤ C * logScale N ^ m * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ *
            (I.h ^ 2 * a₁ / I.pr E back z z' + I.pb E back z z' / I.pu E back z z' +
              ∑ l ∈ ({i, j} : Finset (Fin N)), ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d), I.h * I.pb E back (Z (I.from' back) l) (Z (I.from' back) k) / I.pr E back z z')) := by
  by_cases hCf : 0<Cf
  · obtain ⟨n₁,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
    obtain ⟨n₂,hcore⟩ := miss_core_small
    refine ⟨2000,by norm_num,1,max n₁ n₂,?_⟩
    intro E hE hT N hN hN2 I hI ht Z hZ δ S hδ hlist back hp hhalf i hi j hj hij hn a₁ _ hext
    intro zi zj t ht₁
    have ht' : I.InTime E.T := hT.symm ▸ ht
    have he : 0<E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 hI
    have hed : E.ε N≤I.d/16 := hcore N (by omega) hN2 E.β hE.beta I hI
    have hnear := ratio_d_le_near I hN2 hI
    have hA : 0≤I.h^2*a₁ := (norm_nonneg _).trans (hext i (by simp) t ht₁)
    let Y := Z (I.from' back)
    let r := I.pr E back (Y i) (Y j)
    let u := I.pu E back (Y i) (Y j)
    let b := I.pb E back (Y i) (Y j)
    let ρ := ratioRho I E back (Y i) (Y j) t
    let L := logScale N
    let B := fun l k => I.h * I.pb E back (Y l) (Y k)
    let J := fun l => ((S.erase i).erase j).filter (fun k => I.pr E back (Y l) (Y k)≤I.d)
    obtain ⟨_,hr,hrmin,_,_,_⟩ := ratio_price_min I E hE ht' hN2 back (Y i) (Y j)
    have hρ : 0<ρ := hr.trans_le (hrmin t ht₁)
    have hL : 1≤L := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
    have hu : 0<u := (div_pos hr hh).trans_le (le_max_right _ _)
    have hb : 0≤b := by unfold b Step.pb charge; positivity
    have hB (l k : Fin N) : 0≤B l k := by
      obtain ⟨_,hr',_,_,_,_⟩ := ratio_price_min I E hE ht' hN2 back (Y l) (Y k)
      have hu' : 0<I.pu E back (Y l) (Y k) := (div_pos hr' hh).trans_le (le_max_right _ _)
      unfold B Step.pb charge
      positivity
    have H := ratio_prefix_two I E Z pad Cf cf hE ht' hZ χ hχ he hd hh.le hed hnear S _ δ m₁ hlist hδ back t ht₁ (hhalf t ht₁)
      (fun l hl k hk => by
        obtain ⟨hd1,hd2⟩ := hdwell N (by omega) hN2 I hI E hE ht' back _ _ (hp.speed l hl) (hp.speed k hk)
        exact ⟨hd1,hd2 t ht₁⟩) i j hi hj hij hn a₁ (fun l hl => hext l hl t ht₁)
    change _ ≤ 2*I.h^2*a₁+1792*L*ρ*b/u+_ at H
    change _ ≤ 2000*L^1*ρ*(I.h^2*a₁/r+b/u+∑ l∈({i,j}:Finset (Fin N)),∑ k∈J l,B l k/r)
    rw [pow_one]
    have hfac : 1≤ρ/r := (one_le_div hr).2 (hrmin t ht₁)
    have hfac' : 2≤2000*L*(ρ/r) := by nlinarith
    have hfac'' : 128≤2000*L*(ρ/r) := by nlinarith
    refine H.trans ?_
    calc
      _ ≤ (2000*L*(ρ/r))*(I.h^2*a₁)+(2000*L*ρ)*(b/u)+
           ∑ l∈({i,j}:Finset (Fin N)),∑ k∈J l,(2000*L*(ρ/r))*B l k := by
        apply add_le_add
        · apply add_le_add
          · convert mul_le_mul_of_nonneg_right hfac' hA using 1 <;> ring
          · have hβ := mul_le_mul_of_nonneg_right (show 1792*L*ρ≤2000*L*ρ by nlinarith) (div_nonneg hb hu.le)
            convert hβ using 1 <;> ring
        · apply sum_le_sum
          intro l hl
          apply sum_le_sum
          intro k hk
          convert mul_le_mul_of_nonneg_right hfac'' (hB l k) using 1 <;> ring
      _ = _ := by simp only [mul_add,Finset.mul_sum]; congr 1 <;> try ring
  · refine ⟨1,one_pos,0,0,?_⟩
    intro E hE
    exact (hCf hE.data.C_pos).elim
end ChaosF.Proofs
