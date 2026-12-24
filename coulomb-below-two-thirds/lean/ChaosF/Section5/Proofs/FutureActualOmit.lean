module
public import ChaosF.Section5.Proofs.FutureBinNonneg

@[expose] public section
namespace ChaosF.Proofs
open Finset
namespace FutureActualData
variable {E : Env} {N : ℕ} {I : Step N} {back : Bool} {Z : Config N}
variable {pad Cf cf r Λ : ℝ} {S₀ S : Finset (Fin N)}

theorem price_pos (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) (i j : Fin N) :
    0<I.pr E back (Z i) (Z j) ∧ 0<I.pu E back (Z i) (Z j) ∧ 0≤I.pb E back (Z i) (Z j) := by
  have hh : 0<I.h := h.inner.1 ▸ (future_step_scales N h.Nlarge).1
  have hr := (future_price_min h.env (by have hN := h.Nlarge; omega) I h.time back (Z i) (Z j)).1
  have hu : 0<I.pu E back (Z i) (Z j) := (div_pos hr hh).trans_le (le_max_right _ _)
  exact ⟨hr,hu,by unfold Step.pb charge; positivity⟩

set_option maxHeartbeats 700000 in
/-- Apply all valid first-price bin tests to the actual tuple set,
then forget the bin selection. -/
theorem first_omit (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) {K n : ℕ}
    (hCover : ∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x)
    (L M s : ℝ) (hL : 0≤L) (hΛ : 0≤Λ) (hM : 0≤M) (hs : 0<s)
    (hRow : ∀ i∈S,∑ j∈S.erase i,visitKernel E I r N (I.path E back I.b (Z i)) (I.path E back I.b (Z j))≤L)
    (hBudget : ∀ p : FutureBinIdx K,FutureBinValid N K p →
      FutureTupleBudget futureQuadSupport (fun q=>futureBinFirst E N K I.b r p q (fun i=>I.path E back I.b (Z i))) M n 4 ∧
      FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinFirst E N K I.b r p q (fun i=>I.path E back I.b (Z i)) then 1 else 0) (M/s) n 4) :
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(2*(K:ℝ)^4)*(2*Real.exp 1*(M/s)+8*n*(4*L*Λ^2)) ∧
      ∀ S'⊆S,Disjoint S' O →
        (∑ q∈futureFirstSet S₀ S' (near E I back Z) (hit E I back Z r),
          S4.aStep N*I.pb E back (Z q.1) (Z q.2.2.1)^2/I.pu E back (Z q.1) (Z q.2.2.1))≤
          (2*(K:ℝ)^4)*(2*Real.exp 1*M+8*n*(4*L*Λ^2*s)) := by
  classical
  let w := fun i=>I.path E back I.b (Z i)
  let T := futureFirstSet S₀ S (near E I back Z) (hit E I back Z r)
  let Bins := (univ : Finset (FutureBinIdx K)).filter (FutureBinValid N K)
  let A := fun p : FutureBinIdx K=>T.filter (fun q=>binEdge E I back Z p.1 p.2.1 q.1 q.2.2.1)
  let F := fun p q=>futureBinFirst E N K I.b r p q w
  let v := fun q : FutureQuad N=>S4.aStep N*I.pb E back (Z q.1) (Z q.2.2.1)^2/I.pu E back (Z q.1) (Z q.2.2.1)
  have hv (q : FutureQuad N) : 0≤v q := by
    have hu := (h.price_pos q.1 q.2.2.1).2.1
    have hA := zero_le_one.trans (future_aStep_lower N h.Nlarge).1
    unfold v; positivity
  have hcard : (Bins.card:ℝ)≤2*(K:ℝ)^4 := by
    have hc := card_filter_le (s:=(univ : Finset (FutureBinIdx K))) (p:=FutureBinValid N K)
    have he : ((univ : Finset (FutureBinIdx K)).card:ℝ)=2*(K:ℝ)^4 := by simp [FutureBinIdx]; ring
    exact (by exact_mod_cast hc : (Bins.card:ℝ)≤(univ : Finset (FutureBinIdx K)).card).trans_eq he
  have hV (p : FutureBinIdx K) (hp : p∈Bins) : FutureTupleBudget futureQuadSupport (F p) M n 4 :=
    (hBudget p (mem_filter.mp hp).2).1
  have hFlag (p : FutureBinIdx K) (hp : p∈Bins) : FutureTupleBudget futureQuadSupport (fun q=>if s<F p q then 1 else 0) (M/s) n 4 :=
    (hBudget p (mem_filter.mp hp).2).2
  have hcov (q : FutureQuad N) (hq : q∈T) : ∃ p∈Bins,q∈A p := by
    obtain ⟨p,hp,hq'⟩ := h.first_cover hCover q hq
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,mem_filter.mpr ⟨hq,hq'⟩⟩
  have hDom (p : FutureBinIdx K) (hp : p∈Bins) (q : FutureQuad N) (hq : q∈A p) : v q≤F p q := by
    obtain ⟨hq',hy,hy',hu,hu'⟩ := mem_filter.mp hq
    exact h.first_dom p (mem_filter.mp hp).2 q hq' ⟨hy,hy'⟩ ⟨hu,hu'⟩
  have hInc (p : FutureBinIdx K) (hp : p∈Bins) (i : Fin N) : ((A p).filter (fun q=>i∈futureQuadSupport q)).card≤4*L*Λ^2 :=
    (by exact_mod_cast card_le_card (filter_subset_filter (fun q=>i∈futureQuadSupport q) (filter_subset _ _)) : (((A p).filter (fun q=>i∈futureQuadSupport q)).card:ℝ)≤(T.filter (fun q=>i∈futureQuadSupport q)).card).trans
      ((h.actual_incidence L hL hΛ hRow).1 i)
  obtain ⟨O,hO,hSum⟩ := future_family_omit (n:=n) (d:=4) futureQuadSupport Prod.fst Bins A T F v (4*L*Λ^2) s M
    (by positivity) hs hM hv (fun p _ q=>future_bin_first_nonneg h.Nlarge _ r p q w) hDom hcov hInc hV hFlag
  refine ⟨O,?_,?_⟩
  · have hx := hO.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    exact hx.trans_eq (by norm_num <;> ring <;> tauto)
  · intro S' hS' hno
    let T' := futureFirstSet S₀ S' (near E I back Z) (hit E I back Z r)
    have hsub : T'⊆T := future_first_set_mono _ _ _ _ _ hS'
    have ha (q : FutureQuad N) (hq : q∈T') : q.1∉O :=
      Finset.disjoint_left.mp hno ((future_first_set_mem _ _ _ _ _).mp hq).1
    have hx := (hSum T' hsub ha).trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    exact hx.trans_eq (by norm_num <;> ring <;> tauto)

set_option maxHeartbeats 700000 in
/-- Complete omission budget for one orientation of the wedge term. -/
theorem wedge_omit (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) {K n : ℕ}
    (dir : Bool) (hCover : ∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x)
    (L M s : ℝ) (hL : 0≤L) (hΛ : 0≤Λ) (hM : 0≤M) (hs : 0<s)
    (hRow : ∀ i∈S,∑ j∈S.erase i,visitKernel E I r N (I.path E back I.b (Z i)) (I.path E back I.b (Z j))≤L)
    (hBudget : ∀ p : FutureBinIdx K,FutureBinValid N K p →
      FutureTupleBudget futureQuadSupport (fun q=>futureBinWedge E N K I.b r p q (fun i=>I.path E back I.b (Z i))) M n 4 ∧
      FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinWedge E N K I.b r p q (fun i=>I.path E back I.b (Z i)) then 1 else 0) (M/s) n 4) :
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(2*(K:ℝ)^4)*(2*Real.exp 1*(M/s)+8*n*(4*L*Λ^2)) ∧
      ∀ S'⊆S,Disjoint S' O →
        (∑ q∈futureWedgeSet S₀ S' (near E I back Z) (close E I back Z) (hit E I back Z r) dir,
          I.h*I.pb E back (Z q.1) (Z q.2.2.1)*I.pb E back (Z (if dir then q.2.2.1 else q.1)) (Z q.2.2.2)/I.pr E back (Z q.1) (Z q.2.2.1))≤
          (2*(K:ℝ)^4)*(2*Real.exp 1*M+8*n*(4*L*Λ^2*s)) := by
  classical
  let w := fun i=>I.path E back I.b (Z i)
  let T := futureWedgeSet S₀ S (near E I back Z) (close E I back Z) (hit E I back Z r) dir
  let Bins := (univ : Finset (FutureBinIdx K)).filter (FutureBinValid N K)
  let A := fun p : FutureBinIdx K=>T.filter (fun q=>p.2.2.2.2=dir ∧ binEdge E I back Z p.1 p.2.1 q.1 q.2.2.1 ∧
      binEdge E I back Z p.2.2.1 p.2.2.2.1 (if dir then q.2.2.1 else q.1) q.2.2.2)
  let F := fun p q=>futureBinWedge E N K I.b r p q w
  let v := fun q : FutureQuad N=>I.h*I.pb E back (Z q.1) (Z q.2.2.1)*I.pb E back (Z (if dir then q.2.2.1 else q.1)) (Z q.2.2.2)/I.pr E back (Z q.1) (Z q.2.2.1)
  have hv (q : FutureQuad N) : 0≤v q := by
    obtain ⟨hy,_,hb⟩ := h.price_pos q.1 q.2.2.1
    obtain ⟨_,_,hb'⟩ := h.price_pos (if dir then q.2.2.1 else q.1) q.2.2.2
    have hh : 0<I.h := h.inner.1 ▸ (future_step_scales N h.Nlarge).1
    unfold v; positivity
  have hcard : (Bins.card:ℝ)≤2*(K:ℝ)^4 := by
    have hc := card_filter_le (s:=(univ : Finset (FutureBinIdx K))) (p:=FutureBinValid N K)
    have he : ((univ : Finset (FutureBinIdx K)).card:ℝ)=2*(K:ℝ)^4 := by simp [FutureBinIdx]; ring
    exact (by exact_mod_cast hc : (Bins.card:ℝ)≤(univ : Finset (FutureBinIdx K)).card).trans_eq he
  have hV (p : FutureBinIdx K) (hp : p∈Bins) : FutureTupleBudget futureQuadSupport (F p) M n 4 :=
    (hBudget p (mem_filter.mp hp).2).1
  have hFlag (p : FutureBinIdx K) (hp : p∈Bins) : FutureTupleBudget futureQuadSupport (fun q=>if s<F p q then 1 else 0) (M/s) n 4 :=
    (hBudget p (mem_filter.mp hp).2).2
  have hcov (q : FutureQuad N) (hq : q∈T) : ∃ p∈Bins,q∈A p := by
    obtain ⟨p,hp,hdir,hq'⟩ := h.wedge_cover hCover dir q hq
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,mem_filter.mpr ⟨hq,hdir,hq'⟩⟩
  have hDom (p : FutureBinIdx K) (hp : p∈Bins) (q : FutureQuad N) (hq : q∈A p) : v q≤F p q := by
    obtain ⟨hq',hdir,he₁,he₂⟩ := mem_filter.mp hq
    have hq'' : q∈futureWedgeSet S₀ S (near E I back Z) (close E I back Z) (hit E I back Z r) p.2.2.2.2 := by rw [hdir]; exact hq'
    have hy' := And.intro he₁.1 he₁.2.1
    have hu' := he₁.2.2
    have he := h.wedge_dom p (mem_filter.mp hp).2 q hq'' hy' hu' (by rw [hdir]; exact ⟨he₂.1,he₂.2.1⟩) (by rw [hdir]; exact he₂.2.2)
    simpa only [v,F,hdir] using he
  have hInc (p : FutureBinIdx K) (hp : p∈Bins) (i : Fin N) : ((A p).filter (fun q=>i∈futureQuadSupport q)).card≤4*L*Λ^2 :=
    (by exact_mod_cast card_le_card (filter_subset_filter (fun q=>i∈futureQuadSupport q) (filter_subset _ _)) : (((A p).filter (fun q=>i∈futureQuadSupport q)).card:ℝ)≤(T.filter (fun q=>i∈futureQuadSupport q)).card).trans
      ((h.actual_incidence L hL hΛ hRow).2 dir i)
  obtain ⟨O,hO,hSum⟩ := future_family_omit (n:=n) (d:=4) futureQuadSupport Prod.fst Bins A T F v (4*L*Λ^2) s M
    (by positivity) hs hM hv (fun p _ q=>future_bin_wedge_nonneg h.Nlarge _ r p q w) hDom hcov hInc hV hFlag
  refine ⟨O,?_,?_⟩
  · have hx := hO.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    exact hx.trans_eq (by norm_num <;> ring <;> tauto)
  · intro S' hS' hno
    let T' := futureWedgeSet S₀ S' (near E I back Z) (close E I back Z) (hit E I back Z r) dir
    have hsub : T'⊆T := future_wedge_set_mono _ _ _ _ _ _ _ hS'
    have ha (q : FutureQuad N) (hq : q∈T') : q.1∉O :=
      Finset.disjoint_left.mp hno ((future_wedge_set_mem _ _ _ _ _ _ _).mp hq).1
    have hx := (hSum T' hsub ha).trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    exact hx.trans_eq (by norm_num <;> ring <;> tauto)
end FutureActualData
end ChaosF.Proofs
