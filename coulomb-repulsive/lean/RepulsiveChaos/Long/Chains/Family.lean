module
public import RepulsiveChaos.Long.GroupDefs
public import RepulsiveChaos.Long.Pure.Scales
public import RepulsiveChaos.Stress.Rest.Enumeration

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- Finiteness of the retained excursions of one ordered pair of labels (first conjunct of
`retained_card_le`), from the finite enumeration `scaled_deep_enum` of the deep excursions. -/
theorem retained_finite_pairs {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1)
    (i j : Fin n) : {e : ℝ × ℝ | retainedExcursion a H s rho i j e}.Finite := by
  by_cases hij : i = j
  · subst hij
    refine Set.finite_empty.subset ?_
    rintro e ⟨⟨-, -, -, h1, -⟩, -⟩
    have h0 : scaledR a H e.1 i i = 0 := by simp [scaledR, relR, relX]
    have h2 : scaledR a H e.1 i i = rho := h1
    have := hrho.1
    linarith
  · obtain ⟨count, pairs, -, -, he⟩ := StressRest.scaled_deep_enum p a ha hH hs i j hij
    refine ((Finset.range (count rho)).finite_toSet.image (fun m => pairs m rho)).subset ?_
    rintro e ⟨hd, -⟩
    obtain ⟨m, hm, rfl⟩ := (he rho hrho).2.1 e hd
    exact ⟨m, by simpa using hm, rfl⟩

/-- (FC1) The set of triples `(i,j,e)`, `i<j`, retained, long and clean at a level is finite. -/
theorem passages_finite {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s rho : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) :
    {x : Fin n × Fin n × (ℝ × ℝ) | x.1 < x.2.1 ∧ retainedExcursion a H s rho x.1 x.2.1 x.2.2 ∧
      longPassage p a H s x.1 x.2.2 ∧ cleanLong p a H s x.1 x.2.1 x.2.2}.Finite := by
  have hsub : {x : Fin n × Fin n × (ℝ × ℝ) | x.1 < x.2.1 ∧ retainedExcursion a H s rho x.1 x.2.1 x.2.2 ∧
      longPassage p a H s x.1 x.2.2 ∧ cleanLong p a H s x.1 x.2.1 x.2.2} ⊆
      ⋃ ij : Fin n × Fin n, (fun e => (ij.1, ij.2, e)) ''
        {e : ℝ × ℝ | retainedExcursion a H s rho ij.1 ij.2 e} := by
    intro x hx
    obtain ⟨i, j, e⟩ := x
    have hret : retainedExcursion a H s rho i j e := hx.2.1
    exact mem_iUnion.2 ⟨(i, j), e, hret, rfl⟩
  have hfin : ∀ ij : Fin n × Fin n, ((fun e : ℝ × ℝ => (ij.1, ij.2, e)) ''
      {e : ℝ × ℝ | retainedExcursion a H s rho ij.1 ij.2 e}).Finite :=
    fun ij => (retained_finite_pairs p a ha H s rho hH hs hrho ij.1 ij.2).image _
  exact (Set.finite_iUnion hfin).subset hsub

/-- (FC3) Plumbing: given for every admissible triple a chain (`m`, times) obeying the recursion, the finite set of all
centres is enumerated by `Fintype.equivFin`; injectivity from `(anchor, companion, passage, time)`; `previous` recorded;
`CentreFamily.Valid` unfolds to the hypotheses. -/
theorem centreFamily_of_chains {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (S : Finset (Fin n × Fin n × (ℝ × ℝ)))
    (hS : ∀ x, x ∈ S ↔ (x.1 < x.2.1 ∧ retainedExcursion a H s rho x.1 x.2.1 x.2.2 ∧
      longPassage p a H s x.1 x.2.2 ∧ cleanLong p a H s x.1 x.2.1 x.2.2))
    (chain : Fin n × Fin n × (ℝ × ℝ) → ℕ × (ℕ → ℝ))
    (hchain : ∀ x ∈ S, 2 ≤ (chain x).1 ∧ (chain x).2 0 = x.2.2.1 ∧ (chain x).2 ((chain x).1 - 1) = x.2.2.2 ∧
      ∀ r, r + 1 < (chain x).1 →
        (chain x).2 (r + 1) = min x.2.2.2 ((chain x).2 r + tentHeight p a H s ((chain x).2 r) x.1 / 64) ∧
        (chain x).2 r < (chain x).2 (r + 1)) :
    ∃ fam : CentreFamily n, fam.Valid p a H s rho := by
  -- index set: pairs (triple, step), with step below the length of the chain of the triple
  let T : Finset ((Fin n × Fin n × (ℝ × ℝ)) × ℕ) :=
    (S ×ˢ Finset.range (S.sup fun x => (chain x).1)).filter (fun q => q.2 < (chain q.1).1)
  have hT : ∀ q, q ∈ T ↔ q.1 ∈ S ∧ q.2 < (chain q.1).1 := by
    intro q
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, lt_of_lt_of_le h2 (Finset.le_sup (f := fun x => (chain x).1) h1)⟩, h2⟩
  let cen : (Fin n × Fin n × (ℝ × ℝ)) × ℕ → LongCentre n := fun q =>
    ⟨q.1.1, q.1.2.1, q.1.2.2, (chain q.1).2 q.2,
      if q.2 = 0 then none else some ((chain q.1).2 (q.2 - 1))⟩
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let fam : CentreFamily n := ⟨Fintype.card T, fun q => cen (eT.symm q).1⟩
  have hcen : ∀ z : T, fam.centre (eT z) = cen z.1 := by
    intro z
    show cen (eT.symm (eT z)).1 = cen z.1
    rw [Equiv.symm_apply_apply]
  have hmono : ∀ x ∈ S, ∀ r r', r < r' → r' < (chain x).1 → (chain x).2 r < (chain x).2 r' :=
    fun x hx => strict_of_succ _ _ (fun r hr => ((hchain x hx).2.2.2 r hr).2)
  have hbounds : ∀ x ∈ S, ∀ r, r < (chain x).1 → x.2.2.1 ≤ (chain x).2 r ∧ (chain x).2 r ≤ x.2.2.2 := by
    intro x hx r hr
    obtain ⟨hm, h0, hme, -⟩ := hchain x hx
    constructor
    · rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        rw [h0]
      · rw [← h0]
        exact (hmono x hx 0 r h hr).le
    · have hle : r ≤ (chain x).1 - 1 := by omega
      rcases hle.eq_or_lt with h | h
      · rw [h, hme]
      · rw [← hme]
        exact (hmono x hx r _ h (by omega)).le
  have key : ∀ p1 p2 : T, cen p1.1 = cen p2.1 → p1 = p2 := by
    rintro ⟨⟨x1, r1⟩, h1⟩ ⟨⟨x2, r2⟩, h2⟩ h
    obtain ⟨hS1, hr1⟩ := (hT _).1 h1
    obtain ⟨hS2, hr2⟩ := (hT _).1 h2
    have hA : x1 = x2 := by
      have e1 : x1.1 = x2.1 := congrArg LongCentre.anchor h
      have e2 : x1.2.1 = x2.2.1 := congrArg LongCentre.companion h
      have e3 : x1.2.2 = x2.2.2 := congrArg LongCentre.passage h
      exact Prod.ext e1 (Prod.ext e2 e3)
    subst hA
    have ht : (chain x1).2 r1 = (chain x1).2 r2 := congrArg LongCentre.time h
    have hr : r1 = r2 := by
      rcases lt_trichotomy r1 r2 with hlt | heq | hgt
      · exact absurd ht (ne_of_lt (hmono x1 hS1 r1 r2 hlt hr2))
      · exact heq
      · exact absurd ht (ne_of_gt (hmono x1 hS1 r2 r1 hgt hr1))
    subst hr
    rfl
  refine ⟨fam, ?_, ?_, ?_⟩
  · intro q1 q2 h
    exact eT.symm.injective (key (eT.symm q1) (eT.symm q2) h)
  · intro q
    have hq := (hT _).1 (eT.symm q).2
    obtain ⟨hS1, hr1⟩ := hq
    have hx := (hS _).1 hS1
    refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
    show (chain (eT.symm q).1.1).2 (eT.symm q).1.2 ∈ Icc (eT.symm q).1.1.2.2.1 (eT.symm q).1.1.2.2.2
    exact ⟨(hbounds _ hS1 _ hr1).1, (hbounds _ hS1 _ hr1).2⟩
  · intro i j e hij hret hlong hclean
    have hx : (i, j, e) ∈ S := (hS _).2 ⟨hij, hret, hlong, hclean⟩
    obtain ⟨hm, h0, hme, hrec⟩ := hchain (i, j, e) hx
    have hmemr : ∀ r : Fin (chain (i, j, e)).1, ((i, j, e), r.val) ∈ T :=
      fun r => (hT _).2 ⟨hx, r.isLt⟩
    refine ⟨(chain (i, j, e)).1, hm, fun r => eT ⟨((i, j, e), r.val), hmemr r⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro r1 r2 h
      have h2 := congrArg (fun z : T => z.1.2) (eT.injective h)
      exact Fin.ext h2
    · intro q
      constructor
      · intro hsp
        have hy1 : (eT.symm q).1.1.1 = i := hsp.1
        have hy2 : (eT.symm q).1.1.2.1 = j := hsp.2.1
        have hy3 : (eT.symm q).1.1.2.2 = e := hsp.2.2
        have hyS := (hT _).1 (eT.symm q).2
        have hy : (eT.symm q).1.1 = (i, j, e) := Prod.ext hy1 (Prod.ext hy2 hy3)
        have hlt : (eT.symm q).1.2 < (chain (i, j, e)).1 := by
          have := hyS.2
          rw [hy] at this
          exact this
        refine ⟨⟨(eT.symm q).1.2, hlt⟩, ?_⟩
        have hpair : (⟨((i, j, e), (eT.symm q).1.2), hmemr ⟨(eT.symm q).1.2, hlt⟩⟩ : T) = eT.symm q :=
          Subtype.ext (Prod.ext hy.symm rfl)
        show eT ⟨((i, j, e), (eT.symm q).1.2), _⟩ = q
        rw [hpair, Equiv.apply_symm_apply]
      · rintro ⟨r, rfl⟩
        rw [hcen]
        exact ⟨rfl, rfl, rfl⟩
    · intro r hr0
      dsimp only
      rw [hcen]
      show (chain (i, j, e)).2 r.val = e.1 ∧
        (if r.val = 0 then none else some ((chain (i, j, e)).2 (r.val - 1))) = none
      rw [hr0]
      exact ⟨h0, rfl⟩
    · intro r hr
      dsimp only
      rw [hcen]
      show (chain (i, j, e)).2 r.val = e.2
      have hrv : r.val = (chain (i, j, e)).1 - 1 := by omega
      rw [hrv, hme]
    · intro r r' hr'
      dsimp only
      rw [hcen, hcen]
      have hr1 : r.val + 1 < (chain (i, j, e)).1 := by
        have := r'.isLt
        omega
      obtain ⟨hrec1, hrec2⟩ := hrec r.val hr1
      show (chain (i, j, e)).2 r.val < (chain (i, j, e)).2 r'.val ∧
        (chain (i, j, e)).2 r'.val = min e.2 ((chain (i, j, e)).2 r.val +
          tentHeight p a H s ((chain (i, j, e)).2 r.val) i / 64) ∧
        (if r'.val = 0 then none else some ((chain (i, j, e)).2 (r'.val - 1))) =
          some ((chain (i, j, e)).2 r.val)
      rw [hr']
      refine ⟨hrec2, hrec1, ?_⟩
      rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]

/-- (FC4) Assembly of `finite_centre_chains`: `FC1`, `FC2` with `h = tentHeight · i` and `h₀ = sqrt(η/(k ell)) > 0`
(`tent_height_facts`), `Classical.choose`-style choice of the chains, `FC3`. -/
theorem finite_centre_chains_assembly {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1) :
    ∃ fam : CentreFamily n, fam.Valid p a H s rho := by
  have hH0 : 0 < H := by
    obtain ⟨j₀, -, hH1, -⟩ := hH
    linarith
  have hfin := passages_finite p a ha hH hs hrho
  set S := hfin.toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ (x.1 < x.2.1 ∧ retainedExcursion a H s rho x.1 x.2.1 x.2.2 ∧
      longPassage p a H s x.1 x.2.2 ∧ cleanLong p a H s x.1 x.2.1 x.2.2) := by
    intro x
    rw [hSdef, Set.Finite.mem_toFinset]
    rfl
  have hv := ha.valid
  unfold StressParams.Valid at hv
  obtain ⟨hN2, hk1, -, -, -, -, -, hlam, -⟩ := hv
  have hN2R : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hk1R : (1:ℝ) ≤ p.k := by exact_mod_cast hk1
  have hlog : 0 < logScale p.N := by
    unfold logScale
    apply Real.log_pos
    linarith
  have hη : 0 < tentEta p := by
    unfold tentEta
    exact Real.rpow_pos_of_pos hlog _
  have hL : 0 < ell p H := by
    unfold ell
    exact div_pos hlam (pow_pos hH0 2)
  have hh₀ : 0 < Real.sqrt (tentEta p / (p.k * ell p H)) := by
    apply Real.sqrt_pos.2
    apply div_pos hη
    apply mul_pos _ hL
    linarith
  have hex : ∀ x : Fin n × Fin n × (ℝ × ℝ), ∃ ch : ℕ × (ℕ → ℝ), x ∈ S →
      (2 ≤ ch.1 ∧ ch.2 0 = x.2.2.1 ∧ ch.2 (ch.1 - 1) = x.2.2.2 ∧
        ∀ r, r + 1 < ch.1 →
          ch.2 (r + 1) = min x.2.2.2 (ch.2 r + tentHeight p a H s (ch.2 r) x.1 / 64) ∧
          ch.2 r < ch.2 (r + 1)) := by
    intro x
    by_cases hx : x ∈ S
    · have hxS := (hS x).1 hx
      have hab : x.2.2.1 < x.2.2.2 := hxS.2.1.1.2.1
      obtain ⟨m, hm, t, ht0, htm, hrec⟩ := chain_exists x.2.2.1 x.2.2.2
        (Real.sqrt (tentEta p / (p.k * ell p H))) (fun t => tentHeight p a H s t x.1) hab hh₀
        (fun t => (((tent_height_facts p a ha H s hH hs x.1).2 t).1))
      exact ⟨(m, t), fun _ => ⟨hm, ht0, htm, hrec⟩⟩
    · exact ⟨(0, fun _ => 0), fun h => absurd h hx⟩
  choose chain hchain using hex
  exact centreFamily_of_chains p a H s rho S hS chain (fun x hx => hchain x hx)

end RepulsiveChaos
