module
public import ChaosF.Section4.Proofs.RatioGeometry
public import ChaosF.Section6.Proofs.PairCapKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem ratio_d_le_near {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Scales) : I.d≤dPlus I.h N := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN hI
  have hpow : (N:ℝ)*I.h*I.d^2≤1 := by
    rcases hI with h|h|h <;> rw [h.1,h.2] <;> simp only [scH,scd,sch1,scd1,powScale] <;>
      rw [←Real.rpow_mul_natCast hn.le] <;>
      nth_rw 1 [←Real.rpow_one (N:ℝ)] <;>
      rw [←Real.rpow_add hn,←Real.rpow_add hn] <;>
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hNh : 0<(N:ℝ)*I.h := mul_pos hn hh
  have hle : I.d^2≤((N:ℝ)*I.h)⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hNh).mpr (by linarith)
  unfold dPlus
  apply (pow_le_pow_iff_left₀ hd.le (Real.rpow_nonneg hNh.le _) (by norm_num : (2:ℕ)≠0)).mp
  rw [←Real.rpow_mul_natCast hNh.le]
  convert hle using 1
  norm_num
  rw [Real.rpow_neg_one]
  field_simp [hn.ne',hh.ne']

noncomputable def ratioInnerForce (χ : ℝ → ℝ) {N : ℕ} (I : Step N) (E : Env) (x : Pos) : Pos :=
  radialForce χ (E.K N) (I.d/4) x

theorem ratio_inner_support {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hd : 0<I.d) (hed : E.ε N≤I.d/16)
    (hnear : I.d≤dPlus I.h N) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8) (back : Bool)
    (t : ℝ) (ht : t∈Icc I.a I.b) (i : Fin N) (hi : i∈S) (k : Fin N) (hik : i≠k)
    (hnz : ratioInnerForce χ I E ((Z t i).1-(Z t k).1)≠0) :
    k∈S ∧ I.pr E back (Z (I.from' back) i) (Z (I.from' back) k)≤I.d ∧
      I.near E back (Z (I.from' back) i) (Z (I.from' back) k) := by
  have hx : ‖(Z t i).1-(Z t k).1‖ < I.d/2 := by
    by_contra! hh
    apply hnz
    unfold ratioInnerForce radialForce
    rw [hχ.outer _ ((le_div_iff₀ (by positivity)).mpr (by linarith)),zero_smul]
  have hAdj : (I.graph Z).Adj i k := ⟨hik,Or.inl ⟨t,ht,by linarith⟩⟩
  have hkcomp : k∈I.comp Z i := by simp [Step.comp,hAdj.reachable]
  have hk : k∈S := hlist.list.closed i hi hkcomp
  let x := (Z t i).1-(Z t k).1
  let y := (I.ref E Z back t i).1-(I.ref E Z back t k).1
  have hxy : ‖y‖≤I.d := by
    have he : y=x+((I.ref E Z back t i).1-(Z t i).1)-((I.ref E Z back t k).1-(Z t k).1) := by unfold x y; abel
    rw [he]
    have h1 := hlist.error i hi t ht back
    have h2 := hlist.error k hk t ht back
    have h3 := (norm_sub_le (x+((I.ref E Z back t i).1-(Z t i).1)) ((I.ref E Z back t k).1-(Z t k).1)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev (I.ref E Z back t i).1 (Z t i).1,norm_sub_rev (I.ref E Z back t k).1 (Z t k).1] at h3
    change ‖x‖ < I.d/2 at hx
    linarith
  have hρ : ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) k) t ≤ I.d :=
    max_le (by linarith) hxy
  have hpr : I.pr E back (Z (I.from' back) i) (Z (I.from' back) k)≤I.d := by
    unfold Step.pr
    have hb : BddBelow ((fun u => max (E.ε N) ‖(I.path E back u (Z (I.from' back) i)).1 - (I.path E back u (Z (I.from' back) k)).1‖) '' Icc I.a I.b) :=
      ⟨E.ε N,fun x hx => by obtain ⟨v,hv,rfl⟩ := hx; exact le_max_left _ _⟩
    exact (csInf_le hb ⟨t,ht,rfl⟩).trans hρ
  exact ⟨hk,hpr,hpr.trans hnear⟩

theorem ratio_inner_cap {N : ℕ} (I : Step N) (E : Env)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hζ : Cutoff E.ζ) (he : 0<E.ε N)
    (x y : Pos) (hclose : ‖x-y‖ ≤ max (E.ε N) ‖y‖/2) :
    ‖ratioInnerForce χ I E x‖≤8/(max (E.ε N) ‖y‖)^2 := by
  have hmax : max (E.ε N) ‖y‖/2 ≤ max (E.ε N) ‖x‖ := by
    have hh := norm_sub_norm_le y x
    rw [norm_sub_rev] at hh
    have he' : max (E.ε N) ‖y‖ ≤ max (E.ε N) ‖x‖+‖x-y‖ :=
      max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))) (by linarith [le_max_right (E.ε N) ‖x‖])
    linarith
  have hbound := cap_core_bound hζ he x
  have hm := hχ.range (‖x‖/(I.d/4))
  unfold ratioInnerForce radialForce Env.K
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm.1]
  calc
    _ ≤ ‖coreForce E.ζ (E.ε N) x‖ := mul_le_of_le_one_left (norm_nonneg _) hm.2
    _ ≤ _ := hbound
    _ ≤ 2/(max (E.ε N) ‖y‖/2)^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hmax 2)
    _ = _ := by ring
end ChaosF.Proofs
