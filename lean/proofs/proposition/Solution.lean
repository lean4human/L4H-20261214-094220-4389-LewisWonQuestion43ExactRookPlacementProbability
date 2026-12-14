import Target

open Finset

variable {n : ℕ}

def LW.scan : (k : ℕ) → (Fin k → LewisWon43Mask n) → LewisWon43State n
  | 0, _ => (∅, {∅})
  | k + 1, w => LewisWon43AppendRow (LW.scan k fun i => w i.castSucc) (w (Fin.last k))

theorem LW.all (m : LewisWon43Mask n) : m ∈ LewisWon43AllMasks n := by
  simp [LewisWon43AllMasks]

-- A successor remembers its appended row, so each predecessor contributes once.
theorem LW.step (p : Finset (LewisWon43State n × ℕ))
    (f : LewisWon43State n → ℕ) (hf : ∀ s, s.2 = ∅ → f s = 0) :
    (∑ e ∈ LewisWon43Advance p, f e.1 * e.2) =
      ∑ e ∈ p, (∑ m : LewisWon43Mask n, f (LewisWon43AppendRow e.1 m)) * e.2 := by
  let t := p.biUnion fun e => (LewisWon43AllMasks n).image (LewisWon43AppendRow e.1)
  let u := t.filter fun s => s.2 ≠ ∅
  let weight := fun s : LewisWon43State n =>
    ∑ e ∈ p, if LewisWon43AppendRow e.1 s.1 = s then e.2 else 0
  change (∑ e ∈ u.image (fun s => (s, weight s)), f e.1 * e.2) = _
  rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  simp only [weight, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [sum_mul]
  let a := LewisWon43AppendRow e.1
  have fst (m : LewisWon43Mask n) : (a m).1 = m := rfl
  have sub (m : LewisWon43Mask n) : a m ∈ t :=
    mem_biUnion.mpr ⟨e, he, mem_image.mpr ⟨m, LW.all m, rfl⟩⟩
  rw [← sum_filter]
  let v := u.filter fun s => a s.1 = s
  have hv : v ⊆ univ.image a := by
    intro s hs
    exact mem_image.mpr ⟨s.1, mem_univ _, (mem_filter.mp hs).2⟩
  have inj : Function.Injective a := fun _ _ h => congrArg Prod.fst h
  calc
    _ = ∑ s ∈ univ.image a, f s * e.2 := by
      apply sum_subset hv
      intro s hs hout
      obtain ⟨m, _, rfl⟩ := mem_image.mp hs
      have h : (a m).2 = ∅ := by
        by_contra h
        exact hout (mem_filter.mpr ⟨mem_filter.mpr ⟨sub m, h⟩, rfl⟩)
      rw [hf _ h, zero_mul]
    _ = _ := sum_image inj.injOn

theorem LW.mass (k : ℕ) (f : LewisWon43State n → ℕ) (hf : ∀ s, s.2 = ∅ → f s = 0) :
    (∑ e ∈ LewisWon43PrefixCounts n k, f e.1 * e.2) =
      ∑ w : Fin k → LewisWon43Mask n, f (LW.scan k w) := by
  induction k generalizing f with
  | zero => simp [LewisWon43PrefixCounts, LW.scan]
  | succ k ih =>
    rw [LewisWon43PrefixCounts, LW.step _ f hf,
      ih (fun s => ∑ m : LewisWon43Mask n, f (LewisWon43AppendRow s m))]
    · rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) => LewisWon43Mask n)),
        Fintype.sum_prod_type, sum_comm]
      simp [LW.scan, Fin.snocEquiv]
    · intro s hs
      apply sum_eq_zero
      intro m _
      apply hf
      simp [LewisWon43AppendRow, hs]

variable (W R : Finset (LewisWon43Cell n))

def LW.row (i : Fin n) : LewisWon43Mask n := univ.filter fun c => (i, c) ∈ W

theorem LW.mem_row (i c : Fin n) : c ∈ LW.row W i ↔ (i, c) ∈ W := by
  simp [LW.row]

def LW.last (k : ℕ) : LewisWon43Mask n :=
  univ.filter fun c => ∃ i : Fin n, i.val + 1 = k ∧ (i, c) ∈ W

def LW.occ (k : ℕ) : LewisWon43Mask n :=
  univ.filter fun c => ∃ j : Fin n, j.val < k ∧ (j, c) ∈ R ∧
    ∀ l : Fin n, j ≤ l → l.val < k → (l, c) ∈ W

theorem LW.mem_occ (k : ℕ) (c : Fin n) : c ∈ LW.occ W R k ↔
    ∃ j : Fin n, j.val < k ∧ (j, c) ∈ R ∧
      ∀ l : Fin n, j ≤ l → l.val < k → (l, c) ∈ W := by
  simp [LW.occ]

theorem LW.last_succ (i : Fin n) : LW.last W (i.val + 1) = LW.row W i := by
  ext c
  simp [LW.last, LW.row, Fin.ext_iff.symm]

theorem LW.occ_succ (i : Fin n) (h : LW.row R i ⊆ LW.row W i) :
    LW.occ W R (i.val + 1) = (LW.occ W R i.val ∩ LW.row W i) ∪ LW.row R i := by
  ext c
  rw [LW.mem_occ, mem_union, mem_inter, LW.mem_occ, LW.mem_row, LW.mem_row]
  constructor
  · rintro ⟨j, hj, hr, hw⟩
    by_cases e : j = i
    · exact Or.inr (e ▸ hr)
    · exact Or.inl ⟨⟨j, by omega, hr, fun l hl ht => hw l hl (by omega)⟩,
        hw i (by omega) (by omega)⟩
  · rintro (⟨⟨j, hj, hr, hw⟩, hi⟩ | hr)
    · refine ⟨j, by omega, hr, fun l hl ht => ?_⟩
      by_cases e : l = i
      · exact e.symm ▸ hi
      · exact hw l hl (by omega)
    · refine ⟨i, by omega, hr, fun l hl ht => ?_⟩
      have e : l = i := by omega
      subst l
      exact (LW.mem_row W i c).mp (h ((LW.mem_row R i c).mpr hr))

def LW.valid (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val < k →
    (LW.last W i.val \ LW.row W i) ⊆ LW.occ W R i.val ∧
    LW.row R i ∈ LewisWon43RowChoices (LW.row W i) ∧
    LW.row R i ∩ LW.occ W R i.val = ∅

theorem LW.sub {U S : LewisWon43Mask n} (h : S ∈ LewisWon43RowChoices U) : S ⊆ U :=
  mem_powerset.mp (mem_filter.mp h).1

theorem LW.extend (i : Fin n) (m : LewisWon43Mask n) (v : LW.valid W R i.val) :
    ∃ T, LW.valid W T i.val ∧ LW.occ W T i.val = LW.occ W R i.val ∧ LW.row T i = m := by
  let T := (univ : Finset (LewisWon43Cell n)).filter fun x =>
    if x.1 = i then x.2 ∈ m else x ∈ R
  have before (j c : Fin n) (hj : j.val < i.val) : (j, c) ∈ T ↔ (j, c) ∈ R := by
    have h : j ≠ i := by omega
    simp [T, h]
  have same (k : ℕ) (hk : k ≤ i.val) : LW.occ W T k = LW.occ W R k := by
    ext c
    rw [LW.mem_occ, LW.mem_occ]
    exact exists_congr fun j => and_congr_right fun hj =>
      and_congr_left' (before j c (by omega))
  refine ⟨T, ?_, same _ le_rfl, ?_⟩
  · intro j hj
    have he : LW.row T j = LW.row R j := by
      ext c
      rw [LW.mem_row, LW.mem_row, before j c hj]
    rw [he, same _ hj.le]
    exact v j hj
  · ext c
    simp [LW.row, T]

def LW.prefix (k : ℕ) (hk : k ≤ n) :=
  LW.scan k fun j => LW.row W (j.castLE hk)

theorem LW.prefix_succ (i : Fin n) : LW.prefix W (i.val + 1) i.isLt =
    LewisWon43AppendRow (LW.prefix W i.val i.isLt.le) (LW.row W i) := rfl

theorem LW.first (k : ℕ) (hk : k ≤ n) : (LW.prefix W k hk).1 = LW.last W k := by
  cases k with
  | zero => simp [LW.prefix, LW.scan, LW.last]
  | succ k => exact (LW.last_succ W ⟨k, hk⟩).symm

theorem LW.reachable (k : ℕ) (hk : k ≤ n) (s : LewisWon43Mask n) :
    s ∈ (LW.prefix W k hk).2 ↔ ∃ T, LW.valid W T k ∧ LW.occ W T k = s := by
  induction k generalizing s with
  | zero =>
    simp [LW.prefix, LW.scan, LW.valid, LW.occ, eq_comm]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    rw [LW.prefix_succ W i]
    simp only [LewisWon43AppendRow, mem_biUnion, mem_filter, mem_image,
      LW.first, i, ih]
    constructor
    · rintro ⟨u, ⟨⟨T, v, rfl⟩, cover⟩, m, ⟨choice, disj⟩, rfl⟩
      obtain ⟨Q, old, same, row⟩ := LW.extend W T i m v
      refine ⟨Q, ?_, ?_⟩
      · intro j hj
        by_cases h : j.val < k
        · exact old j h
        · have e : j = i := by apply Fin.ext; change j.val = k; omega
          subst j
          rw [same, row]
          exact ⟨cover, choice, disj⟩
      · rw [LW.occ_succ W Q i (row.symm ▸ LW.sub choice), same, row]
    · rintro ⟨T, v, rfl⟩
      obtain ⟨cover, choice, disj⟩ := v i (Nat.lt_succ_self k)
      refine ⟨LW.occ W T k, ⟨⟨T, fun j hj => v j (by omega), rfl⟩, cover⟩,
        LW.row T i, ⟨choice, disj⟩, ?_⟩
      exact (LW.occ_succ W T i (LW.sub choice)).symm

theorem LW.across (i c d : Fin n) :
    LewisWon43Interval c d ⊆ LW.row W i ↔ LewisWon43SameAcross W (i,c) (i,d) := by
  simp [LewisWon43SameAcross, LewisWon43Interval, subset_iff, LW.mem_row]

theorem LW.horizontal (i : Fin n) : LW.row R i ∈ LewisWon43RowChoices (LW.row W i) ↔
    LW.row R i ⊆ LW.row W i ∧ ∀ c : Fin n, (i,c) ∈ W →
      ∃! d : LewisWon43Cell n, d ∈ R ∧ LewisWon43SameAcross W (i,c) d := by
  rw [LewisWon43RowChoices, mem_filter, mem_powerset, filter_eq_self]
  refine and_congr_right fun _ => forall_congr' fun c => ?_
  rw [LW.mem_row, card_eq_one]
  refine imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨d, hd⟩
    have hm := mem_filter.mp (hd.symm ▸ mem_singleton_self d :
      d ∈ (LW.row R i).filter fun b => LewisWon43Interval c b ⊆ LW.row W i)
    refine ⟨(i,d), ⟨(LW.mem_row R i d).mp hm.1, (LW.across W i c d).mp hm.2⟩, ?_⟩
    rintro ⟨j,b⟩ ⟨hr, ha⟩
    have e : i = j := ha.1
    subst j
    have hb : b ∈ (LW.row R i).filter (fun x => LewisWon43Interval c x ⊆ LW.row W i) :=
      mem_filter.mpr ⟨(LW.mem_row R i b).mpr hr, (LW.across W i c b).mpr ha⟩
    rw [hd, mem_singleton] at hb
    exact congrArg (Prod.mk i) hb
  · rintro ⟨⟨j,d⟩, ⟨hr, ha⟩, hu⟩
    have e : i = j := ha.1
    subst j
    refine ⟨d, ?_⟩
    ext b
    rw [mem_filter, LW.mem_row, LW.across, mem_singleton]
    exact ⟨fun hb => congrArg Prod.snd (hu (i,b) hb), fun h => h.symm ▸ And.intro hr ha⟩

-- A break immediately below a white cell forces the rook to lie above the cut.
theorem LW.cover (h : LewisWon43IsComplete W R) (k : ℕ) (c : Fin n)
    (hl : c ∈ LW.last W k) (gap : ∀ i : Fin n, i.val = k → (i,c) ∉ W) :
    c ∈ LW.occ W R k := by
  obtain ⟨l, rfl, hw⟩ := (mem_filter.mp hl).2
  obtain ⟨⟨j,d⟩, ⟨hr, hd⟩, _⟩ := (h.2 (l,c) hw).2
  change c = d ∧ ∀ t : Fin n, min l j ≤ t → t ≤ max l j → (t,c) ∈ W at hd
  obtain ⟨rfl, hd⟩ := hd
  have hj : j.val < l.val + 1 := by
    by_contra hn
    let t : Fin n := ⟨l.val + 1, by omega⟩
    exact gap t rfl (hd t (min_le_of_left_le (by change l.val ≤ l.val + 1; omega))
      (le_max_of_le_right (by change l.val + 1 ≤ j.val; omega)))
  exact (LW.mem_occ W R _ _).mpr ⟨j, hj, hr, fun t lo hi =>
    hd t (min_le_of_right_le lo) (le_max_of_le_left (by omega))⟩

theorem LW.no_second (h : LewisWon43IsComplete W R) (i : Fin n) :
    LW.row R i ∩ LW.occ W R i.val = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨r, o⟩ := mem_inter.mp hc
  have hr := (LW.mem_row R i c).mp r
  have hw := h.1 hr
  obtain ⟨j, hj, hjr, run⟩ := (LW.mem_occ W R _ _).mp o
  have hi : LewisWon43SameDown W (i,c) (i,c) := by
    refine ⟨rfl, fun l lo hi => ?_⟩
    simp only [min_self, max_self] at lo hi
    exact (le_antisymm hi lo).symm ▸ hw
  have hjd : LewisWon43SameDown W (i,c) (j,c) := by
    refine ⟨rfl, fun l lo hi => ?_⟩
    change min i j ≤ l at lo
    change l ≤ max i j at hi
    rw [min_eq_right (show j ≤ i by omega)] at lo
    rw [max_eq_left (show j ≤ i by omega)] at hi
    by_cases e : l = i
    · exact e.symm ▸ hw
    · exact run l lo (by omega)
  have e : i = j := congrArg Prod.fst ((h.2 (i,c) hw).2.unique ⟨hr, hi⟩ ⟨hjr, hjd⟩)
  omega

theorem LW.necessary (h : LewisWon43IsComplete W R) :
    LW.valid W R n ∧ LW.occ W R n = LW.last W n := by
  constructor
  · intro i _
    refine ⟨?_, (LW.horizontal W R i).mpr ⟨?_, fun c hc => (h.2 (i,c) hc).1⟩,
      LW.no_second W R h i⟩
    · intro c hc
      obtain ⟨hl, hn⟩ := mem_sdiff.mp hc
      apply LW.cover W R h _ c hl
      intro l he
      have e : l = i := Fin.ext he
      subst l
      exact fun hw => hn ((LW.mem_row W i c).mpr hw)
    · intro c hc
      exact (LW.mem_row W i c).mpr (h.1 ((LW.mem_row R i c).mp hc))
  · ext c
    constructor
    · intro hc
      obtain ⟨j, _, _, run⟩ := (LW.mem_occ W R _ _).mp hc
      let l : Fin n := ⟨n - 1, by omega⟩
      have he : l.val + 1 = n := by change n - 1 + 1 = n; omega
      exact mem_filter.mpr ⟨mem_univ _, l, he, run l (by omega) l.isLt⟩
    · exact fun hl => LW.cover W R h n c hl (fun l e => by omega)

def LW.link (c i j : Fin n) : Prop :=
  ∀ t : Fin n, min i j ≤ t → t ≤ max i j → (t,c) ∈ W

theorem LW.join (c i j l : Fin n) (a : LW.link W c i j) (b : LW.link W c i l) :
    LW.link W c j l := by
  intro t lo hi
  by_cases h : min i j ≤ t ∧ t ≤ max i j
  · exact a t h.1 h.2
  · apply b t <;> simp only [min_le_iff, le_max_iff] at * <;> omega

theorem LW.exists_rook (v : LW.valid W R n) (fin : LW.occ W R n = LW.last W n)
    (i c : Fin n) (hw : (i,c) ∈ W) :
    ∃ j, (j,c) ∈ R ∧ LW.link W c i j := by
  classical
  let s := univ.filter fun l : Fin n => i ≤ l ∧ LW.link W c i l
  have start : i ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _, le_rfl, fun t lo hi => ?_⟩
    simp only [min_self, max_self] at lo hi
    exact (le_antisymm hi lo).symm ▸ hw
  let l := s.max' ⟨i, start⟩
  obtain ⟨hil, run⟩ := (mem_filter.mp (show l ∈ s from s.max'_mem _)).2
  have hl : c ∈ LW.last W (l.val + 1) := by
    rw [LW.last_succ, LW.mem_row]
    exact run l (min_le_right _ _) (le_max_right _ _)
  have occupied : c ∈ LW.occ W R (l.val + 1) := by
    by_cases h : l.val + 1 = n
    · rw [h, fin]
      rw [h] at hl
      exact hl
    let b : Fin n := ⟨l.val + 1, by omega⟩
    apply (v b b.isLt).1
    refine mem_sdiff.mpr ⟨hl, fun hb => ?_⟩
    have lt : l < b := by change l.val < l.val + 1; omega
    have h' : b ∈ s := by
      have hib := hil.trans lt.le
      refine mem_filter.mpr ⟨mem_univ _, hib, fun t lo hi => ?_⟩
      rw [min_eq_left hib] at lo
      rw [max_eq_right hib] at hi
      by_cases e : t = b
      · subst t
        exact (LW.mem_row W b c).mp hb
      · change t.val ≤ l.val + 1 at hi
        have ne : t.val ≠ l.val + 1 := fun he => e (Fin.ext he)
        exact run t (min_le_of_left_le lo) (le_max_of_le_right (by omega))
    exact (not_le_of_gt lt) (s.le_max' b h')
  obtain ⟨j, hj, hr, segment⟩ := (LW.mem_occ W R _ _).mp occupied
  refine ⟨j, hr, LW.join W c l i j ?_ ?_⟩
  · intro t lo hi
    rw [min_comm] at lo
    rw [max_comm] at hi
    exact run t lo hi
  · intro t lo hi
    rw [min_eq_right (show j ≤ l by omega)] at lo
    rw [max_eq_left (show j ≤ l by omega)] at hi
    exact segment t lo (by omega)

theorem LW.exclude (v : LW.valid W R n) (c j l : Fin n) (hj : (j,c) ∈ R)
    (hl : (l,c) ∈ R) (h : LW.link W c j l) (lt : j < l) : False := by
  have hc : c ∈ LW.occ W R l.val := by
    refine (LW.mem_occ W R _ _).mpr ⟨j, lt, hj, fun t lo hi => ?_⟩
    exact h t (min_le_of_left_le lo) (le_max_of_le_right (by omega))
  have hm := mem_inter.mpr ⟨(LW.mem_row R l c).mpr hl, hc⟩
  rw [(v l l.isLt).2.2] at hm
  exact notMem_empty _ hm

theorem LW.sufficient (v : LW.valid W R n) (fin : LW.occ W R n = LW.last W n) :
    LewisWon43IsComplete W R := by
  constructor
  · rintro ⟨i,c⟩ hr
    exact (LW.mem_row W i c).mp (LW.sub (v i i.isLt).2.1 ((LW.mem_row R i c).mpr hr))
  · rintro ⟨i,c⟩ hw
    refine ⟨((LW.horizontal W R i).mp (v i i.isLt).2.1).2 c hw, ?_⟩
    obtain ⟨j, hr, run⟩ := LW.exists_rook W R v fin i c hw
    refine ⟨(j,c), ⟨hr, rfl, run⟩, ?_⟩
    rintro ⟨l,d⟩ ⟨hl, hd⟩
    have e : c = d := hd.1
    subst d
    rcases lt_trichotomy j l with h | h | h
    · exact (LW.exclude W R v c j l hr hl (LW.join W c i j l run hd.2) h).elim
    · exact congrArg (fun t => (t,c)) h.symm
    · exact (LW.exclude W R v c l j hl hr (LW.join W c i l j hd.2 run) h).elim

def LW.rows (n : ℕ) : Finset (LewisWon43Cell n) ≃ (Fin n → LewisWon43Mask n) where
  toFun := LW.row
  invFun f := univ.filter fun x => x.2 ∈ f x.1
  left_inv s := by ext x; simp [LW.mem_row]
  right_inv f := by funext i; ext c; simp [LW.row]

theorem LW.accept :
    (LW.scan n (LW.rows n W)).1 ∈ (LW.scan n (LW.rows n W)).2 ↔
      ∃ T, LewisWon43IsComplete W T := by
  change (LW.prefix W n le_rfl).1 ∈ (LW.prefix W n le_rfl).2 ↔ _
  rw [LW.first, LW.reachable]
  exact exists_congr fun T =>
    ⟨fun h => LW.sufficient W T h.1 h.2, LW.necessary W T⟩

theorem LW.count (n : ℕ) : LewisWon43AdmittingCount n = LewisWon43RecurrenceCount n := by
  classical
  let f := fun s : LewisWon43State n => if s.1 ∈ s.2 then (1 : ℕ) else 0
  have hf : ∀ s, s.2 = ∅ → f s = 0 := by
    intro s h
    simp [f, h]
  have h := LW.mass n f hf
  rw [← Equiv.sum_comp (LW.rows n)] at h
  have all : (univ : Finset (LewisWon43Cell n)).powerset = univ := by ext; simp
  rw [LewisWon43AdmittingCount, all, LewisWon43RecurrenceCount, sum_filter]
  simp only [f, LW.accept, ite_mul, one_mul, zero_mul] at h
  rw [h]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  rw [LW.count]
