module
public import ChaosF.Section4.Proofs.RatioPairIntegral

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter
set_option backward.isDefEq.respectTransparency false

/-- Bounds on a closed prefix, simultaneously for all its near retained pairs. -/
def ratioHalf {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (S : Finset (Fin N)) (back : Bool) (t : ℝ) : Prop :=
  ∀ v∈uIcc (I.from' back) t, ∀ i∈S, ∀ j∈S, i≠j →
    I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
    ‖((Z v i).1-(Z v j).1)-((I.ref E Z back v i).1-(I.ref E Z back v j).1)‖ ≤
      ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) v/2

theorem ratio_weight_le_h {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (he : 0<E.ε N) (hh : 0≤I.h)
    (back : Bool) (z z' : Phase) (t : ℝ) (ht₁ : t∈Icc I.a I.b) :
    (∫ v in Icc I.a I.b, |t-v| *(charge N/(ratioRho I E back z z' v)^2)) ≤
    I.h*(∫ v in Icc I.a I.b, charge N/(ratioRho I E back z z' v)^2) := by
  let ρ := ratioRho I E back z z'
  let g := fun v => charge N/(ρ v)^2
  have hq : 0≤charge N := by unfold charge; positivity
  have hρ : ContinuousOn ρ (Icc I.a I.b) :=
    continuousOn_const.sup' ((ratio_path_cont I E hE ht back z).fst.sub (ratio_path_cont I E hE ht back z').fst).norm
  have hg : ContinuousOn g (Icc I.a I.b) :=
    continuousOn_const.div (hρ.pow 2) (fun v _ => pow_ne_zero _ (he.trans_le (le_max_left _ _)).ne')
  have hw : ContinuousOn (fun v => |t-v| *g v) (Icc I.a I.b) :=
    (continuousOn_const.sub continuousOn_id).abs.mul hg
  change (∫ v in Icc I.a I.b,|t-v| *g v)≤I.h*(∫ v in Icc I.a I.b,g v)
  rw [←integral_const_mul]
  apply setIntegral_mono_on hw.integrableOn_Icc (hg.const_mul _).integrableOn_Icc measurableSet_Icc
  intro v hv
  apply mul_le_mul_of_nonneg_right _ (by unfold g; positivity)
  exact abs_le.mpr ⟨by linarith [ht₁.1,hv.2,ht.length],by linarith [ht₁.2,hv.1,ht.length]⟩

theorem ratio_pr_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.pr E back z z'=I.pr E back z' z := by simp [Step.pr,norm_sub_rev]
theorem ratio_pu_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.pu E back z z'=I.pu E back z' z := by
  unfold Step.pu
  rw [ratio_pr_symm I E back z z',norm_sub_rev]
theorem ratio_pb_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.pb E back z z'=I.pb E back z' z := by
  unfold Step.pb
  rw [ratio_pr_symm I E back z z',ratio_pu_symm I E back z z']
theorem ratio_rho_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (t : ℝ) :
    ratioRho I E back z z' t=ratioRho I E back z' z t := by simp [ratioRho,norm_sub_rev]

set_option maxHeartbeats 600000 in
/-- The prefix estimate at one endpoint of a near pair. Its own partner
has the weighted dwell bound, and each other partner the unweighted one. -/
theorem ratio_prefix_one {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hh : 0≤I.h)
    (hed : E.ε N≤I.d/16) (hnear : I.d≤dPlus I.h N)
    (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ) (hlist : I.IsContactList E Z δ Λ m₁ S)
    (hδ : δ≤I.d/8) (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b)
    (hhalf : ratioHalf I E Z S back t)
    (hdwell : ∀ l∈S, ∀ k∈S,
      let z := Z (I.from' back) l
      let z' := Z (I.from' back) k
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back z z' v)^2)≤16*I.pb E back z z' ∧
      (∫ v in Icc I.a I.b,|t-v| *(charge N/(ratioRho I E back z z' v)^2)) ≤
        112*logScale N*ratioRho I E back z z' t*I.pb E back z z'/I.pu E back z z')
    (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j)
    (hijnear : I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
    (a₁ : ℝ) (hext : ‖∫ u in I.from' back..t,(t-u)•
      (∑ k∈univ.erase i, charge N•outForce χ E.ζ (E.ε N) I.d ((Z u i).1-(Z u k).1) -
        RepulsiveChaos.E E.f u (I.ref E Z back u i).1)‖≤I.h^2*a₁) :
    ‖(Z t i).1-(I.ref E Z back t i).1‖ ≤ I.h^2*a₁+
      896*logScale N*ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) t*
        I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) / I.pu E back (Z (I.from' back) i) (Z (I.from' back) j) +
      ∑ k∈((S.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) i) (Z (I.from' back) k)≤I.d),
        128*I.h*I.pb E back (Z (I.from' back) i) (Z (I.from' back) k) := by
  classical
  let C := ((S.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) i) (Z (I.from' back) k)≤I.d)
  let F := fun k => ratioIntegral χ I E Z back t i k
  let z := Z (I.from' back) i
  let z' := Z (I.from' back) j
  have hsub := uIcc_subset_Icc (miss_from_mem ht back) ht₁
  have hjC : j∉C := by simp [C]
  have hC : insert j C ⊆ univ.erase i := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · simp [hij.symm]
    · have hh' := (mem_erase.mp (mem_erase.mp (mem_filter.mp hk).1).2).1
      simp [hh']
  have hzero (k : Fin N) (hk : k∈univ.erase i) (hk' : k∉insert j C) : F k=0 := by
    apply ratio_integral_zero I E Z χ hχ hd hed hnear S Λ δ m₁ hlist hδ back t i k hi (ne_of_mem_erase hk).symm hsub
    intro hk''
    apply hk'
    apply Finset.mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hk' (h ▸ Finset.mem_insert_self _ _),mem_erase.mpr ⟨ne_of_mem_erase hk,hk''.1⟩⟩,hk''.2⟩
  have hsum : ∑ k∈univ.erase i,F k = F j+∑ k∈C,F k := by
    rw [←sum_insert hjC]
    exact (sum_subset hC hzero).symm
  have hjb := ratio_integral_cap I E Z hE ht hZ χ hχ he back t ht₁ i j hij
    (fun v hv => hhalf v hv i hi j hj hij hijnear)
  have hjb' : ‖F j‖ ≤ 896*logScale N*ratioRho I E back z z' t*I.pb E back z z'/I.pu E back z z' := by
    refine hjb.trans ?_
    calc
      _ ≤ 8*(112*logScale N*ratioRho I E back z z' t*I.pb E back z z'/I.pu E back z z') :=
        mul_le_mul_of_nonneg_left (hdwell i hi j hj).2 (by norm_num)
      _ = _ := by ring
  have hkb (k : Fin N) (hk : k∈C) : ‖F k‖≤128*I.h*I.pb E back z (Z (I.from' back) k) := by
    have hk' := mem_filter.mp hk
    have hki := mem_erase.mp (mem_erase.mp hk'.1).2
    have hb := ratio_integral_cap I E Z hE ht hZ χ hχ he back t ht₁ i k hki.1.symm
      (fun v hv => hhalf v hv i hi k hki.2 hki.1.symm (hk'.2.trans hnear))
    refine hb.trans ?_
    calc
      _ ≤ 8*(I.h*(∫ v in Icc I.a I.b, charge N/(ratioRho I E back z (Z (I.from' back) k) v)^2)) :=
        mul_le_mul_of_nonneg_left (ratio_weight_le_h I E hE ht he hh back z _ t ht₁) (by norm_num)
      _ ≤ 8*(I.h*(16*I.pb E back z (Z (I.from' back) k))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdwell i hi k hki.2).1 hh) (by norm_num)
      _ = _ := by ring
  rw [ratio_target_duhamel I E Z pad Cf cf hE ht hZ χ hχ he hd back i t ht₁]
  change ‖_ + ∑ k∈univ.erase i,F k‖ ≤ _
  rw [hsum]
  exact (norm_add_le _ _).trans (by
    have h1 := norm_add_le (F j) (∑ k∈C,F k)
    have h2 := (norm_sum_le C F).trans (sum_le_sum hkb)
    linarith)

set_option maxHeartbeats 600000 in
/-- Two endpoint estimates, giving the exact price structure of the relative bound on a prefix. -/
theorem ratio_prefix_two {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hh : 0≤I.h)
    (hed : E.ε N≤I.d/16) (hnear : I.d≤dPlus I.h N)
    (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ) (hlist : I.IsContactList E Z δ Λ m₁ S)
    (hδ : δ≤I.d/8) (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b)
    (hhalf : ratioHalf I E Z S back t)
    (hdwell : ∀ l∈S, ∀ k∈S,
      let z := Z (I.from' back) l
      let z' := Z (I.from' back) k
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back z z' v)^2)≤16*I.pb E back z z' ∧
      (∫ v in Icc I.a I.b,|t-v| *(charge N/(ratioRho I E back z z' v)^2)) ≤
        112*logScale N*ratioRho I E back z z' t*I.pb E back z z'/I.pu E back z z')
    (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j)
    (hijnear : I.near E back (Z (I.from' back) i) (Z (I.from' back) j))

    (a₁ : ℝ) (hext : ∀ l∈({i,j}:Finset (Fin N)), ‖∫ u in I.from' back..t,(t-u)•
      (∑ k∈univ.erase l, charge N•outForce χ E.ζ (E.ε N) I.d ((Z u l).1-(Z u k).1) -
        RepulsiveChaos.E E.f u (I.ref E Z back u l).1)‖≤I.h^2*a₁) :
    ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖ ≤
      2*I.h^2*a₁+
      1792*logScale N*ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) t*
        I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) / I.pu E back (Z (I.from' back) i) (Z (I.from' back) j) +
      ∑ l∈({i,j}:Finset (Fin N)), ∑ k∈((S.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k)≤I.d),
        128*I.h*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k) := by
  classical
  have hback : I.near E back (Z (I.from' back) j) (Z (I.from' back) i) := by
    unfold Step.near at *
    rw [ratio_pr_symm I E back (Z (I.from' back) j) (Z (I.from' back) i)]
    exact hijnear
  have hi' := ratio_prefix_one I E Z pad Cf cf hE ht hZ χ hχ he hd hh hed hnear S Λ δ m₁ hlist hδ back t ht₁ hhalf hdwell i j hi hj hij hijnear a₁ (hext i (by simp))
  have hj' := ratio_prefix_one I E Z pad Cf cf hE ht hZ χ hχ he hd hh hed hnear S Λ δ m₁ hlist hδ back t ht₁ hhalf hdwell j i hj hi hij.symm hback a₁ (hext j (by simp))
  have herase : (S.erase j).erase i = (S.erase i).erase j := by ext k; simp [and_left_comm]
  rw [ratio_rho_symm I E back (Z (I.from' back) j) (Z (I.from' back) i),
    ratio_pb_symm I E back (Z (I.from' back) j) (Z (I.from' back) i),
    ratio_pu_symm I E back (Z (I.from' back) j) (Z (I.from' back) i),herase] at hj'
  rw [sum_insert (by simp [hij]),sum_singleton]
  have heq : ((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1) =
      ((Z t i).1-(I.ref E Z back t i).1)-((Z t j).1-(I.ref E Z back t j).1) := by abel
  rw [heq]
  exact (norm_sub_le _ _).trans (by convert add_le_add hi' hj' using 1 <;> ring)

end ChaosF.Proofs
