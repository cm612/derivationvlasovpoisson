module

public import RieszChaos.ProofsB.StrongProfile.Jet.FlowJet
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section
namespace RepulsiveChaos.ExampleSplit
open Set CoulombCutoff
open scoped ContDiff

/-- Isometric passage from the iterated derivative of the derivative to
the next iterated derivative, including differences at two points. -/
theorem jet_norm_iterated_fderiv_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m : ℕ) (g : Pos→W) (x y : Pos) :
    ‖iteratedFDeriv ℝ m (fderiv ℝ g) x-iteratedFDeriv ℝ m (fderiv ℝ g) y‖ =
      ‖iteratedFDeriv ℝ (m+1) g x-iteratedFDeriv ℝ (m+1) g y‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply]
  let L := (continuousMultilinearCurryRightEquiv' ℝ m Pos W).symm
  change _=‖L (iteratedFDeriv ℝ m (fderiv ℝ g) x)-L (iteratedFDeriv ℝ m (fderiv ℝ g) y)‖
  rw [← L.map_sub,L.norm_map]

theorem jet_norm_iterated_zero_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : Pos→W) (x y : Pos) :
    ‖iteratedFDeriv ℝ 0 g x-iteratedFDeriv ℝ 0 g y‖=‖g x-g y‖ := by
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]

/-- Simultaneous induction on a possibly unbounded family: order zero
needs a bound on the function, positive orders only on its derivatives. -/
theorem jet_of_holder_uniform_aux {β : ℝ} (hβ0 : 0<β) (hβ1 : β≤1) (m : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a b : ℝ} {g : ℝ→Pos→W}
    (hc : ContinuousOn (fun p : ℝ×Pos=>g p.1 p.2) (Icc a b ×ˢ univ)) (K : ℝ),
    (∀ t∈Icc a b,ContDiff ℝ m (g t)) →
    (∀ t∈Icc a b,∀ j≤m, (1≤j ∨ m=0) → ∀ x,‖iteratedFDeriv ℝ j (g t) x‖≤K) →
    (∀ t∈Icc a b,∀ x y : Pos,‖x-y‖≤1→
      ‖iteratedFDeriv ℝ m (g t) x-iteratedFDeriv ℝ m (g t) y‖≤K*‖x-y‖^β) →
      JetH unitW β m W (fun t : Icc a b=>g t) := by
  induction m with
  | zero =>
    intro W _ _ a b g hc K hd hb hH
    have hcont : Continuous (fun p : (Icc a b)×Pos=>g p.1 p.2) :=
      hc.comp_continuous (continuous_subtypeVal.comp continuous_fst |>.prodMk continuous_snd) (fun p=>⟨p.1.2,mem_univ _⟩)
    refine ⟨hcont,⟨K,?_⟩,K,?_⟩
    · intro t x
      simpa [unitW] using hb t.1 t.2 0 le_rfl (Or.inr rfl) x
    · intro t x y hxy
      simpa [unitW,jet_norm_iterated_zero_sub] using hH t.1 t.2 x y hxy
  | succ m ih =>
    intro W _ _ a b g hc K hd hb hH
    have hcont : Continuous (fun p : (Icc a b)×Pos=>g p.1 p.2) :=
      hc.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd) (fun p=>⟨p.1.2,mem_univ _⟩)
    have hd' (t : ℝ) (ht : t∈Icc a b) : Differentiable ℝ (g t) :=
      (hd t ht).differentiable (by norm_cast)
    have hDbd (t : ℝ) (ht : t∈Icc a b) (x : Pos) : ‖fderiv ℝ (g t) x‖≤K := by
      simpa only [norm_iteratedFDeriv_one] using hb t ht 1 (by omega) (Or.inl le_rfl) x
    have hDd (t : ℝ) (ht : t∈Icc a b) : ContDiff ℝ m (fderiv ℝ (g t)) :=
      (contDiff_succ_iff_fderiv.mp (by simpa only [Nat.cast_succ] using hd t ht)).2.2
    have hDc : ContinuousOn (fun p : ℝ×Pos=>fderiv ℝ (g p.1) p.2) (Icc a b ×ˢ univ) := by
      by_cases hm : m=0
      · have hH1 (t : ℝ) (ht : t∈Icc a b) (x y : Pos) (hxy : ‖x-y‖≤1) :
            ‖fderiv ℝ (g t) x-fderiv ℝ (g t) y‖≤K*‖x-y‖^β := by
          have hh := hH t ht x y hxy
          rw [hm,zero_add,← jet_norm_iterated_fderiv_sub 0,jet_norm_iterated_zero_sub] at hh
          exact hh
        apply continuousOn_fderiv_of_holder hβ0 hc hd' (H:=3*|K|)
        intro t ht x y
        by_cases hxy : ‖x-y‖≤1
        · exact (hH1 t ht x y hxy).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K,abs_nonneg K]) (Real.rpow_nonneg (norm_nonneg _) _))
        · have hp : 1≤‖x-y‖^β := Real.one_le_rpow (le_of_not_ge hxy) hβ0.le
          calc
            _≤‖fderiv ℝ (g t) x‖+‖fderiv ℝ (g t) y‖ := norm_sub_le _ _
            _≤3*|K| := by linarith [hDbd t ht x,hDbd t ht y,abs_nonneg K,le_abs_self K]
            _≤_ := le_mul_of_one_le_right (by positivity) hp
      · have hm1 : 1≤m := by omega
        apply continuousOn_fderiv_of_holder (γ:=1) zero_lt_one hc hd' (H:=K)
        intro t ht x y
        rw [Real.rpow_one]
        exact (convex_univ : Convex ℝ (univ : Set Pos)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _=>(hDd t ht).differentiable (by exact_mod_cast hm) z)
          (fun z _=>by
            rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
            exact hb t ht 2 (by omega) (Or.inl (by omega)) z)
          (mem_univ y) (mem_univ x)
    refine ⟨hcont,(fun t=>hd' t.1 t.2),⟨K,fun t x=>by simpa [unitW] using hDbd t.1 t.2 x⟩,?_⟩
    apply ih hDc K hDd
    · intro t ht j hj _ x
      rw [norm_iteratedFDeriv_fderiv]
      exact hb t ht (j+1) (Nat.succ_le_succ hj) (Or.inl (by omega)) x
    · intro t ht x y hxy
      rw [jet_norm_iterated_fderiv_sub]
      exact hH t ht x y hxy

/-- (V5) Joint Hölder jets from uniform slice regularity. -/
theorem jet_of_holder_uniform {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} {g : ℝ → Pos → W}
    (hc : Continuous fun p : ℝ × Pos => g p.1 p.2) (K : ℝ)
    (hd : ∀ t ∈ Icc a b, ContDiff ℝ m (g t))
    (hb : ∀ t ∈ Icc a b, ∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (g t) x‖ ≤ K)
    (hH : ∀ t ∈ Icc a b, ∀ x y : Pos, ‖x - y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (g t) x - iteratedFDeriv ℝ m (g t) y‖ ≤ K * ‖x - y‖ ^ β) :
    JetH unitW β m W (fun t : Icc a b => g t) := by
  apply jet_of_holder_uniform_aux hβ0 hβ1 m hc.continuousOn K hd _ hH
  intro t ht j hj hj' x
  exact hb t ht j (by rcases hj' with h|h <;> omega) hj x

end RepulsiveChaos.ExampleSplit
