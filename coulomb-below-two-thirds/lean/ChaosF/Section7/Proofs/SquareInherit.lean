module
public import ChaosF.Section4.FrameDefs
public import ChaosF.Section3.Proofs.MeetProb

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem reference_position_propagation (T pad Cf cf : ℝ) (E : Env)
    (hE : E.Good pad Cf cf) (hT : E.T=T) (s u : ℝ) (hs : s∈Icc 0 T) (hu : u∈Icc 0 T)
    (z₁ z₂ : Phase) :
    ‖(E.φ u s z₁).1-(E.φ u s z₂).1‖ ≤
      ‖z₁.1-z₂.1‖ + ‖z₁-z₂‖*Real.exp (max 1 Cf*|u-s| )*|u-s|  := by
  subst T
  have hpad := hE.data.pad_pos
  have hwin (v : ℝ) (hv : v∈Icc 0 E.T) : v∈paddedWindow E.T pad :=
    ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hs' := hwin s hs
  by_cases h : s≤u
  · have hδ : 0≤u-s := sub_nonneg.mpr h
    have hW (v : ℝ) (hv : v∈Icc s (s+(u-s))) : v∈paddedWindow E.T pad :=
      hwin v ⟨hs.1.trans hv.1,by linarith [hv.2,hu.2]⟩
    have hF (v : ℝ) (hv : v∈Icc s (s+(u-s))) (x y : Pos) :
        ‖RepulsiveChaos.E E.f v x-RepulsiveChaos.E E.f v y‖≤Cf*‖x-y‖ :=
      sp_E_lip E.T pad Cf cf E.f hE.data v (hW v hv) x y
    have h0 : ‖E.φ s s z₁-E.φ s s z₂‖≤‖z₁-z₂‖ := by rw [hE.flow.self s hs',hE.flow.self s hs']
    have hD := (sp_drift Cf (u-s) ‖z₁-z₂‖ s (fun v => E.φ v s z₁) (fun v => E.φ v s z₂)
      (RepulsiveChaos.E E.f) hδ (fun v hv => hE.flow.deriv s hs' v (hW v hv) z₁)
      (fun v hv => hE.flow.deriv s hs' v (hW v hv) z₂) hF h0 u ⟨h,by linarith⟩).1
    rw [hE.flow.self s hs',hE.flow.self s hs'] at hD
    rw [abs_of_nonneg hδ]
    calc
      _ ≤ ‖(E.φ u s z₁).1-(E.φ u s z₂).1-(z₁.1-z₂.1)‖+‖z₁.1-z₂.1‖ := by
        have hh := norm_add_le ((E.φ u s z₁).1-(E.φ u s z₂).1-(z₁.1-z₂.1)) (z₁.1-z₂.1)
        rw [sub_add_cancel] at hh
        exact hh
      _ ≤ _ := by linarith
  · have hδ : 0≤s-u := by linarith
    let R : Phase →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Pos Pos).prod (-ContinuousLinearMap.snd ℝ Pos Pos)
    let a := fun v : ℝ => R (E.φ (s-v) s z₁)
    let b := fun v : ℝ => R (E.φ (s-v) s z₂)
    let F := fun v : ℝ => RepulsiveChaos.E E.f (s-v)
    have hW (v : ℝ) (hv : v∈Icc 0 (0+(s-u))) : s-v∈paddedWindow E.T pad :=
      hwin _ ⟨by linarith [hv.2,hu.1],by linarith [hv.1,hs.2]⟩
    have hder (z : Phase) (v : ℝ) (hv : v∈Icc 0 (0+(s-u))) :
        HasDerivAt (fun r => R (E.φ (s-r) s z))
          ((R (E.φ (s-v) s z)).2,F v (R (E.φ (s-v) s z)).1) v := by
      have hh := (hE.flow.deriv s hs' (s-v) (hW v hv) z).comp_const_sub s v
      have hh' := R.hasFDerivAt.comp_hasDerivAt v hh
      simpa [R,F,Function.comp_def] using hh'
    have hF (v : ℝ) (hv : v∈Icc 0 (0+(s-u))) (x y : Pos) :
        ‖F v x-F v y‖≤Cf*‖x-y‖ := sp_E_lip E.T pad Cf cf E.f hE.data _ (hW v hv) x y
    have h0 : ‖a 0-b 0‖≤‖z₁-z₂‖ := by
      simp only [a,b,sub_zero,hE.flow.self s hs']
      rw [←map_sub,Prod.norm_def,Prod.norm_def]
      simp [R,norm_sub_rev]
    have hD := (sp_drift Cf (s-u) ‖z₁-z₂‖ 0 a b F hδ (hder z₁) (hder z₂) hF h0 (s-u) ⟨hδ,by linarith⟩).1
    have hD' : ‖(E.φ u s z₁).1-(E.φ u s z₂).1-(z₁.1-z₂.1)‖ ≤ ‖z₁-z₂‖*Real.exp (max 1 Cf*(s-u))*(s-u) := by
      simpa [a,b,R,show s-(s-u)=u by ring,hE.flow.self s hs'] using hD
    rw [abs_of_nonpos (by linarith : u-s≤0),neg_sub]
    calc
      _ ≤ ‖(E.φ u s z₁).1-(E.φ u s z₂).1-(z₁.1-z₂.1)‖+‖z₁.1-z₂.1‖ := by
        have hh := norm_add_le ((E.φ u s z₁).1-(E.φ u s z₂).1-(z₁.1-z₂.1)) (z₁.1-z₂.1)
        rw [sub_add_cancel] at hh
        exact hh
      _ ≤ _ := by linarith

theorem interval_chain_cover (n : ℕ) (hn : 1≤n) (t : ℕ→ℝ) (ht : Monotone t)
    (u : ℝ) (hu : u∈Icc (t 0) (t n)) : ∃ k<n, u∈Icc (t k) (t (k+1)) := by
  induction n with
  | zero => omega
  | succ n IH =>
    by_cases h : t n≤u
    · exact ⟨n,by omega,⟨h,hu.2⟩⟩
    · have hn' : 1≤n := by
        by_contra! hnn
        have h0 : n=0 := by omega
        subst n
        exact h hu.1
      obtain ⟨k,hk,hku⟩ := IH hn' ⟨hu.1,le_of_lt (lt_of_not_ge h)⟩
      exact ⟨k,by omega,hku⟩

theorem chain_length_bound (n : ℕ) (t : ℕ→ℝ) (l' : ℝ)
    (h : ∀ k<n, t (k+1)-t k≤l') : t n-t 0≤(n:ℝ)*l' := by
  induction n with
  | zero => simp
  | succ n IH =>
    have hh := IH (fun k hk => h k (by omega))
    have hh' := h n (by omega)
    push_cast
    linarith

theorem chain_norm_bound {V : Type*} [SeminormedAddCommGroup V] (n : ℕ) (F : ℕ→V)
    (d : ℕ→ℝ) (hd : ∀ j<n, 0≤d j) (hF : ∀ j<n, ‖F (j+1)-F j‖≤d j)
    (j : ℕ) (hj : j≤n) : ‖F j-F 0‖≤∑ k∈Finset.range n,d k := by
  have hprefix : ∀ m≤n, ‖F m-F 0‖≤∑ k∈Finset.range m,d k := by
    intro m hm
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Finset.sum_range_succ]
      have hh := norm_add_le (F (m+1)-F m) (F m-F 0)
      rw [sub_add_sub_cancel] at hh
      exact hh.trans (by linarith [hF m (by omega),IH (by omega)])
  exact (hprefix j hj).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (fun k hk _ => hd k (Finset.mem_range.mp hk)))

theorem square_inherit_proof (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ (N : ℕ) (Z : ℝ → Config N) (n : ℕ) (t : ℕ → ℝ) (l l' A : ℝ), 0 < l' → l' ≤ l → l ≤ 1 → 0 ≤ A → 1 ≤ n → (n : ℝ) * l' ≤ 4 * l → Monotone t → 0 ≤ t 0 → t n ≤ T →
      (∀ k < n, t (k + 1) - t k ≤ l') → ∀ S : Finset (Fin N),
      (∀ k < n, ∀ back : Bool, ∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc (t k) (t (k + 1)), let z := E.bar Z (if back then t (k + 1) else t k) u i
        ‖(Z u i).1 - z.1‖ ≤ l' * s i ∧ ‖(Z u i).2 - z.2‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ A * l') →
      ∀ back : Bool, ∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc (t 0) (t n), ‖(Z u i).1 - (E.bar Z (if back then t n else t 0) u i).1‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ C * A * (l ^ 4 / l') := by
  classical
  let D := 1+4*Real.exp (max 1 Cf*4)
  let M := 1+2*D
  have hD : 0<D := by dsimp [D]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨16*M^2,by positivity,?_⟩
  intro E hE hT N Z n t l l' A hl' hll hl hA hn hnl ht ht0 htn hstep S hlocal back
  have hl0 : 0<l := hl'.trans_le hll
  let s : ℕ → Fin N → ℝ := fun k => if hk : k<n then Classical.choose (hlocal k hk back) else 0
  have hs (k : ℕ) (hk : k<n) := Classical.choose_spec (hlocal k hk back)
  have hs' (k : ℕ) (hk : k<n) : (∀ i∈S, ∀ u∈Icc (t k) (t (k+1)), let z := E.bar Z (if back then t (k+1) else t k) u i
      ‖(Z u i).1-z.1‖≤l'*s k i ∧ ‖(Z u i).2-z.2‖≤s k i) ∧ ∑ i∈S,(s k i)^2≤A*l' := by
    have he : s k = Classical.choose (hlocal k hk back) := by simp [s,hk]
    rw [he]
    exact hs k hk
  have htlen : t n-t 0≤4*l := (chain_length_bound n t l' hstep).trans hnl
  have htI (k : ℕ) (hk : k≤n) : t k∈Icc 0 T := ⟨ht0.trans (ht (Nat.zero_le _)),(ht hk).trans htn⟩
  have hwin (v : ℝ) (hv : v∈Icc 0 T) : v∈paddedWindow E.T pad := by
    rw [hT]
    exact ⟨by linarith [hv.1,hE.data.pad_pos],by linarith [hv.2,hE.data.pad_pos]⟩
  have habs (u : ℝ) (hu : u∈Icc (t 0) (t n)) (k : ℕ) (hk : k≤n) : |u-t k|≤4*l := by
    apply abs_le.mpr
    constructor <;> linarith [hu.1,hu.2,ht (Nat.zero_le k),ht hk,htlen]
  let Ssum := fun i => ∑ k∈Finset.range n, |s k i|
  refine ⟨fun i => M*l*Ssum i,?_,?_⟩
  · intro i hi u hu
    have huT : u∈Icc 0 T := ⟨ht0.trans hu.1,hu.2.trans htn⟩
    let F := fun j => (E.φ u (t j) (Z (t j) i)).1
    have hlink (k : ℕ) (hk : k<n) : ‖F (k+1)-F k‖≤D*l* |s k i| := by
      let v := if back then t k else t (k+1)
      let w := if back then t (k+1) else t k
      have hv : v∈Icc (t k) (t (k+1)) := by
        dsimp [v]; cases back <;> simp [ht (Nat.le_succ k)]
      have hvT : v∈Icc 0 T := ⟨(htI k hk.le).1.trans hv.1,hv.2.trans (htI (k+1) (by omega)).2⟩
      have hwT : w∈Icc 0 T := by dsimp [w]; cases back <;> simp [htI k hk.le,htI (k+1) (by omega)]
      let z₁ := Z v i
      let z₂ := E.φ v w (Z w i)
      have hh := (hs' k hk).1 i hi v hv
      have hx : ‖z₁.1-z₂.1‖≤l'* |s k i| := by
        exact hh.1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hl'.le)
      have hV : ‖z₁.2-z₂.2‖≤|s k i| := hh.2.trans (le_abs_self _)
      have hphase : ‖z₁-z₂‖≤|s k i| := by
        rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
        exact max_le (hx.trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith))) hV
      have hav : |u-v| ≤4*l := by dsimp [v]; cases back <;> simpa using habs u hu _ (by omega)
      have hprop := reference_position_propagation T pad Cf cf E hE hT v u hvT huT z₁ z₂
      have hcomp : E.φ u v z₂=E.φ u w (Z w i) := hE.flow.comp u (hwin u huT) v (hwin v hvT) w (hwin w hwT) _
      rw [hcomp] at hprop
      have H : ‖(E.φ u v z₁).1-(E.φ u w (Z w i)).1‖≤D*l* |s k i| := by
        refine hprop.trans ?_
        calc
          _ ≤ l'* |s k i|+|s k i| *Real.exp (max 1 Cf*4)* (4*l) := by
            have hK : 0≤max 1 Cf := (by linarith : 0≤(1:ℝ)).trans (le_max_left _ _)
            have h4 : |u-v| ≤ 4 := hav.trans (by linarith)
            have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h4 hK)
            exact add_le_add hx (mul_le_mul (mul_le_mul hphase hexp (by positivity) (abs_nonneg _)) hav (abs_nonneg _) (by positivity))
          _ ≤ l* |s k i|+|s k i| *Real.exp (max 1 Cf*4)*(4*l) := by gcongr
          _ = _ := by dsimp [D]; ring
      cases back <;> simpa [F,v,w,z₁,norm_sub_rev] using H
    have htel (j : ℕ) (hj : j≤n) : ‖F j-F 0‖≤D*l*Ssum i := by
      have hh := chain_norm_bound n F (fun k => D*l* |s k i|) (fun k _ => by positivity) hlink j hj
      simpa [Ssum,Finset.mul_sum] using hh
    obtain ⟨k,hk,hku⟩ := interval_chain_cover n hn t ht u hu
    let j := if back then k+1 else k
    have hj : j≤n := by dsimp [j]; cases back <;> simp <;> omega
    have hloc : ‖(Z u i).1-F j‖≤l'* |s k i| := by
      cases back <;> simpa [F,j,Env.bar] using ((hs' k hk).1 i hi u hku).1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hl'.le)
    have hsum : |s k i|≤Ssum i := by
      unfold Ssum
      exact Finset.single_le_sum (f := fun k => |s k i|) (fun k _ => abs_nonneg _) (Finset.mem_range.mpr hk)
    have hjend : ‖F j-F (if back then n else 0)‖≤2*D*l*Ssum i := by
      cases back
      · exact (htel j hj).trans (by nlinarith [show 0≤D*l*Ssum i by positivity])
      · have hh := norm_add_le (F j-F 0) (F 0-F n)
        rw [sub_add_sub_cancel,norm_sub_rev (F 0) (F n)] at hh
        exact hh.trans (by linarith [htel j hj,htel n le_rfl])
    calc
      _ ≤ ‖(Z u i).1-F j‖+‖F j-F (if back then n else 0)‖ := by
        have hh := norm_add_le ((Z u i).1-F j) (F j-F (if back then n else 0))
        rw [sub_add_sub_cancel] at hh
        cases back <;> exact hh
      _ ≤ l'* |s k i|+2*D*l*Ssum i := add_le_add hloc hjend
      _ ≤ _ := by
        have hh : l'* |s k i|≤l*Ssum i := mul_le_mul hll hsum (abs_nonneg _) hl0.le
        dsimp [M]
        linarith
  · have hsq (i : Fin N) : (Ssum i)^2≤(n:ℝ)*∑ k∈Finset.range n,(s k i)^2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.range n) (f := fun k => (1:ℝ)) (g := fun k => |s k i|)
      simpa [Ssum,Finset.sum_const,Finset.card_range,sq_abs] using h
    calc
      _ = (M*l)^2*∑ i∈S,(Ssum i)^2 := by simp_rw [mul_pow,←Finset.mul_sum]
      _ ≤ (M*l)^2*∑ i∈S,(n:ℝ)*∑ k∈Finset.range n,(s k i)^2 := by gcongr; exact hsq _
      _ = (M*l)^2*(n:ℝ)*∑ k∈Finset.range n,∑ i∈S,(s k i)^2 := by rw [←Finset.mul_sum,Finset.sum_comm]; ring
      _ ≤ (M*l)^2*(n:ℝ)*∑ _k∈Finset.range n,A*l' := by gcongr; exact (hs' _ (Finset.mem_range.mp ‹_›)).2
      _ = (M*l)^2*(n:ℝ)^2*A*l' := by simp; ring
      _ ≤ _ := by
        have hN : (n:ℝ)≤4*l/l' := (le_div_iff₀ hl').2 hnl
        have hsN : (n:ℝ)^2≤(4*l/l')^2 := pow_le_pow_left₀ (by positivity) hN 2
        calc
          _ ≤ (M*l)^2*(4*l/l')^2*A*l' := by gcongr
          _ = _ := by field_simp; ring

end ChaosF.Proofs
