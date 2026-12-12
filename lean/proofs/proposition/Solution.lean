import Target

abbrev TL := Fin 3 → ℕ
abbrev tu (L : TL) : ThetaVertex L := .inl 0
abbrev tv (L : TL) : ThetaVertex L := .inl 1

-- Coordinates run from zero to the path length, including both terminals.
def tp (L : TL) (i : Fin 3) (x : ℕ) : ThetaVertex L :=
  if hx : 0 < x then
    if hy : x < L i then .inr ⟨i, ⟨x-1, by omega⟩⟩ else tv L
  else tu L

variable {L : TL} {i j : Fin 3} {x y : ℕ}

lemma tpZ (L : TL) (i : Fin 3) : tp L i 0 = tu L := by simp [tp]
lemma tpN (h : 0 < L i) : tp L i (L i) = tv L := by simp [tp,h]
lemma tpI (h : 0 < x) (k : x < L i) :
    tp L i x = .inr ⟨i, ⟨x-1, by omega⟩⟩ := by simp [tp,h,k]
lemma tpS (i : Fin 3) (k : Fin (L i - 1)) : tp L i (k.val+1) = .inr ⟨i,k⟩ := by
  rw [tpI (by omega) (by omega)]
  rfl

lemma tpEq (h : 0 < x) (k : x < L i) (e : tp L i x = tp L j y) :
    i = j ∧ x = y := by
  rw [tpI h k] at e
  unfold tp at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  obtain ⟨rfl,he⟩ := Sigma.mk.inj (Sum.inr.inj e)
  have hh := congrArg Fin.val (eq_of_heq he)
  dsimp at hh
  exact ⟨rfl, by omega⟩

lemma tpInj (hx : x ≤ L i) (hy : y ≤ L i) (e : tp L i x = tp L i y) :
    x = y := by
  by_cases h : 0 < x ∧ x < L i
  · exact (tpEq h.1 h.2 e).2
  by_cases k : 0 < y ∧ y < L i
  · exact (tpEq k.1 k.2 e.symm).2.symm
  unfold tp at e
  split at e <;> split at e <;> try split at e <;> try split at e
  all_goals first | omega | simp [tu,tv] at e

lemma tpAdj (h : x < L i) : (thetaGraph L).Adj (tp L i x) (tp L i (x+1)) := by
  have hn : tp L i x ≠ tp L i (x+1) := fun e => by
    have := tpInj (by omega) h e
    omega
  refine ⟨hn, Or.inl ?_⟩
  by_cases hz : x = 0
  · subst x
    rw [tpZ]
    by_cases hs : 1 < L i
    · rw [tpI (by omega) hs]
      exact ⟨rfl,rfl⟩
    · have hl : 0+1 = L i := by omega
      rw [hl,tpN h]
      exact ⟨rfl,rfl,i,hl.symm⟩
  rw [tpI (by omega) h]
  by_cases hs : x+1 < L i
  · rw [tpI (by omega) hs]
    exact ⟨rfl,show x-1+1 = x+1-1 by omega⟩
  · have hl : x+1 = L i := by omega
    rw [hl,tpN (by omega)]
    exact ⟨rfl,show x-1+1 = L i-1 by omega⟩

def tStep (u v : ThetaVertex L) := ∃ i x, x < L i ∧ u = tp L i x ∧ v = tp L i (x+1)

lemma tpDir {u v : ThetaVertex L} (h :
    match u, v with
    | .inl a, .inl b => a = 0 ∧ b = 1 ∧ ∃ i, L i = 1
    | .inl a, .inr ⟨_, k⟩ => a = 0 ∧ k.val = 0
    | .inr ⟨i,k⟩, .inl b => b = 1 ∧ k.val + 1 = L i - 1
    | .inr ⟨i,k⟩, .inr ⟨j,l⟩ => i = j ∧ k.val + 1 = l.val) : tStep u v := by
  rcases u with a|⟨i,k⟩ <;> rcases v with b|⟨j,l⟩ <;> dsimp only at h
  · obtain ⟨rfl,rfl,i,hi⟩ := h
    exact ⟨i,0,by omega,(tpZ L i).symm,by rw [show 0+1 = L i by omega,tpN (by omega)]⟩
  · obtain ⟨rfl,hl⟩ := h
    exact ⟨j,0,by omega,(tpZ L j).symm,by rw [← tpS j l,hl]⟩
  · obtain ⟨rfl,hk⟩ := h
    exact ⟨i,k.val+1,by omega,(tpS i k).symm,by rw [show k.val+1+1 = L i by omega,tpN (by omega)]⟩
  · obtain ⟨rfl,hk⟩ := h
    exact ⟨i,k.val+1,by omega,(tpS i k).symm,by rw [← tpS i l,hk]⟩

lemma tpEdges {u v : ThetaVertex L} (h : (thetaGraph L).Adj u v) :
    tStep u v ∨ tStep v u := by
  rw [thetaGraph,SimpleGraph.fromRel_adj] at h
  exact h.2.imp tpDir tpDir

lemma tpAll (pos : ∀ i, 0 < L i) (v : ThetaVertex L) :
    ∃ i x, x ≤ L i ∧ v = tp L i x := by
  rcases v with a|⟨i,k⟩
  · fin_cases a
    · exact ⟨0,0,Nat.zero_le _,(tpZ _ _).symm⟩
    · exact ⟨0,L 0,le_rfl,(tpN (pos 0)).symm⟩
  exact ⟨i,k.val+1,by omega,(tpS _ _).symm⟩

variable {a b c p A B : ℕ}

structure TGood (L : TL) : Prop where
  pos : ∀ i, 0 < L i
  lo : ∀ i, L 0 ≤ L i
  long : ∀ i, i ≠ 0 → 2 ≤ L i

lemma tSorted (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hb : 2 ≤ b) :
    TGood (thetaLengths a b c) := by
  constructor <;> intro i <;> fin_cases i <;> simp [thetaLengths] <;> omega

lemma tReach (i : Fin 3) (h : x ≤ L i) :
    (thetaGraph L).Reachable (tu L) (tp L i x) := by
  induction x with
  | zero => rw [tpZ]
  | succ x ih => exact (ih (by omega)).trans (tpAdj h).reachable

lemma tConn (g : TGood L) : (thetaGraph L).Connected := by
  constructor
  intro u v
  obtain ⟨i,x,h,rfl⟩ := tpAll g.pos u
  obtain ⟨j,y,k,rfl⟩ := tpAll g.pos v
  exact (tReach i h).symm.trans (tReach j k)

lemma tpLe (g : TGood L) (h : x ≤ y) (k : y ≤ L i) :
    (thetaGraph L).dist (tp L i x) (tp L i y) ≤ y-x := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    have ht := (tConn g).dist_triangle (u := tp L i x) (v := tp L i y) (w := tp L i (y+1))
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (tpAdj k)] at ht
    specialize ih (by omega)
    omega

lemma tLip {V : Type} {G : SimpleGraph V} (f : V → ℕ)
    (h : ∀ u v, G.Adj u v → f u ≤ f v + 1) {u v : V} (w : G.Walk u v) :
    f u ≤ f v + w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have := h _ _ a
    rw [SimpleGraph.Walk.length_cons]
    omega

def tVia (n A B x : ℕ) := min (x + A) (n-x + B)
def tDirect (n p A B x : ℕ) := min (x-p + (p-x)) (tVia n A B x)
def tVal (L : TL) (i : Fin 3) (p A B : ℕ) (j : Fin 3) (x : ℕ) :=
  if j = i then tDirect (L j) p A B x else tVia (L j) A B x

def tLab (L : TL) (i : Fin 3) (p A B : ℕ) : ThetaVertex L → ℕ
  | .inl u => if u = 0 then A else B
  | .inr ⟨j,k⟩ => tVal L i p A B j (k.val+1)

lemma tLabEq (g : TGood L) (hp : p ≤ L i) (ha : A ≤ p) (hb : B ≤ L i - p)
    (hab : A ≤ B + L 0) (hba : B ≤ A + L 0) (h : x ≤ L j) :
    tLab L i p A B (tp L j x) = tVal L i p A B j x := by
  have := g.lo j
  rcases Nat.eq_zero_or_pos x with rfl|hz
  · rw [tpZ]
    change A = _
    unfold tVal tDirect tVia
    split <;> subst_vars <;> omega
  rcases h.eq_or_lt with rfl|k
  · rw [tpN hz]
    change B = _
    unfold tVal tDirect tVia
    split <;> subst_vars <;> omega
  rw [tpI hz k]
  simp only [tLab,Nat.sub_add_cancel hz]

-- The route through either terminal gives an upper bound. A label changing
-- by at most one per edge supplies the matching lower bound.
lemma tFormula (g : TGood L) (hp : p ≤ L i) (h : x ≤ L j)
    (ha : A = min p (L i-p + L 0)) (hb : B = min (L i-p) (p + L 0)) :
    (thetaGraph L).dist (tp L j x) (tp L i p) = tVal L i p A B j x := by
  have conn := tConn g
  have hl := tpLe g (Nat.zero_le p) hp
  rw [tpZ] at hl
  have hr := tpLe g hp le_rfl
  rw [tpN (g.pos i),SimpleGraph.dist_comm] at hr
  have huv := tpLe g (Nat.zero_le (L 0)) le_rfl
  rw [tpZ,tpN (g.pos 0)] at huv
  have hvu := huv
  rw [SimpleGraph.dist_comm] at hvu
  have hA : (thetaGraph L).dist (tu L) (tp L i p) ≤ A := by
    have := conn.dist_triangle (u := tu L) (v := tv L) (w := tp L i p)
    omega
  have hB : (thetaGraph L).dist (tv L) (tp L i p) ≤ B := by
    have := conn.dist_triangle (u := tv L) (v := tu L) (w := tp L i p)
    omega
  apply le_antisymm
  · have hx := tpLe g (Nat.zero_le x) h
    rw [tpZ,SimpleGraph.dist_comm] at hx
    have hy := tpLe g h le_rfl
    rw [tpN (g.pos j)] at hy
    have ht := conn.dist_triangle (u := tp L j x) (v := tu L) (w := tp L i p)
    have hs := conn.dist_triangle (u := tp L j x) (v := tv L) (w := tp L i p)
    have via : (thetaGraph L).dist (tp L j x) (tp L i p) ≤ tVia (L j) A B x := by
      unfold tVia
      omega
    unfold tVal
    split
    · subst j
      apply le_min _ via
      rcases le_total x p with k|k
      · exact (tpLe g k hp).trans (by omega)
      rw [SimpleGraph.dist_comm]
      exact (tpLe g k h).trans (by omega)
    exact via
  have heq : ∀ j x, x ≤ L j → tLab L i p A B (tp L j x) = tVal L i p A B j x :=
    fun _ _ hx => tLabEq g hp (by omega) (by omega) (by omega) (by omega) hx
  have step : ∀ u v, @tStep L u v →
      tLab L i p A B u ≤ tLab L i p A B v + 1 ∧
      tLab L i p A B v ≤ tLab L i p A B u + 1 := by
    rintro _ _ ⟨k,y,hy,rfl,rfl⟩
    rw [heq _ _ hy.le,heq _ _ hy]
    unfold tVal tDirect tVia
    split <;> omega
  obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist (tp L j x) (tp L i p)
  have hk := tLip (tLab L i p A B) (fun u v ha =>
    (tpEdges ha).elim (fun d => (step u v d).1) (fun d => (step v u d).2)) w
  rw [hw, heq _ _ h, heq _ _ hp] at hk
  simpa [tVal,tDirect] using hk

lemma tFirstInj (g : TGood L) : Function.Injective (fun i => tp L i 1) := by
  intro i j h
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · exact hi.trans hj.symm
    exact (tpEq (by decide) (g.long j hj) h.symm).1.symm
  exact (tpEq (by decide) (g.long i hi) h).1

lemma tLastInj (g : TGood L) : Function.Injective (fun i => tp L i (L i-1)) := by
  intro i j h
  have hi := g.pos i
  have hj := g.pos j
  by_cases ki : i = 0
  · by_cases kj : j = 0
    · exact ki.trans kj.symm
    have := g.long j kj
    exact (tpEq (by omega) (by omega) h.symm).1.symm
  have := g.long i ki
  exact (tpEq (by omega) (by omega) h).1

def tRes (L : TL) (s : Finset (ThetaVertex L)) :=
  ∀ u v : ThetaVertex L, u ≠ v → ∃ w ∈ s, (thetaGraph L).dist u w ≠ (thetaGraph L).dist v w

lemma tMin (g : TGood L) : ∃ s, tRes L s ∧ s.card = metricDimension (thetaGraph L) := by
  classical
  have h : {n : ℕ | ∃ s : Finset (ThetaVertex L), s.card = n ∧ tRes L s}.Nonempty := by
    refine ⟨_,Finset.univ,rfl,?_⟩
    intro u v h
    exact ⟨v,Finset.mem_univ _, by rw [SimpleGraph.dist_self]; exact mt (tConn g).dist_eq_zero_iff.mp h⟩
  obtain ⟨s,hs,hres⟩ := Nat.sInf_mem h
  exact ⟨s,hres,hs⟩

lemma tLower (g : TGood L) : 2 ≤ metricDimension (thetaGraph L) := by
  obtain ⟨s,hs,he⟩ := tMin g
  by_contra! hc
  have one := Finset.card_le_one.mp (show s.card ≤ 1 by omega)
  obtain ⟨w,hw,_⟩ := hs (tu L) (tv L) (by simp [tu,tv])
  let d := fun v => (thetaGraph L).dist w v
  have inj : Function.Injective d := by
    intro u v huv
    by_contra h
    obtain ⟨z,hz,hne⟩ := hs u v h
    rw [one _ hz _ hw,SimpleGraph.dist_comm,SimpleGraph.dist_comm (u := v)] at hne
    exact hne huv
  have step (i : Fin 3) : d (tp L i 1) = d (tu L) + 1 ∨ d (tp L i 1) = d (tu L) - 1 := by
    have ha := tpAdj (g.pos i)
    rw [tpZ] at ha
    exact (ha.diff_dist_adj (u := w)).resolve_left (fun h => ha.ne (inj h).symm)
  have ne (i j : Fin 3) (h : i ≠ j) : d (tp L i 1) ≠ d (tp L j 1) :=
    fun he => h (tFirstInj g (inj he))
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h01 := ne 0 1 (by decide)
  have h02 := ne 0 2 (by decide)
  have h12 := ne 1 2 (by decide)
  omega

variable {q m : ℕ}

noncomputable def tPair (u v z : ThetaVertex L) := ((thetaGraph L).dist z u, (thetaGraph L).dist z v)

lemma tTwo (g : TGood L) {u v : ThetaVertex L} (h : Function.Injective (tPair u v)) :
    metricDimension (thetaGraph L) = 2 := by
  classical
  apply le_antisymm _ (tLower g)
  refine le_trans (b := ({u,v} : Finset _).card) (Nat.sInf_le ?_) Finset.card_le_two
  refine ⟨{u,v},rfl,?_⟩
  intro x y hxy
  by_contra! hn
  exact hxy (h (Prod.ext (hn u (by simp)) (hn v (by simp))))

lemma tParts (g : TGood L) (w : ThetaVertex L) :
    (∃ x, 0 < x ∧ x < L 0 ∧ w = tp L 0 x) ∨
    (∃ x, x ≤ L 1 ∧ w = tp L 1 x) ∨
    (∃ x, 0 < x ∧ x < L 2 ∧ w = tp L 2 x) := by
  rcases w with u|⟨i,k⟩
  · right; left
    fin_cases u
    · exact ⟨0,Nat.zero_le _,(tpZ _ _).symm⟩
    exact ⟨L 1,le_rfl,(tpN (g.pos 1)).symm⟩
  have hk := k.isLt
  fin_cases i
  · change k.val < L 0 - 1 at hk
    exact .inl ⟨k.val+1,by omega,by omega,(tpS _ _).symm⟩
  · change k.val < L 1 - 1 at hk
    exact .inr (.inl ⟨k.val+1,by omega,(tpS _ _).symm⟩)
  change k.val < L 2 - 1 at hk
  exact .inr (.inr ⟨k.val+1,by omega,by omega,(tpS _ _).symm⟩)

lemma tByParts (g : TGood L) {u v : ThetaVertex L}
    (f₀ f₁ f₂ : ℕ → ℕ × ℕ)
    (e₀ : ∀ x, x ≤ L 0 → tPair u v (tp L 0 x) = f₀ x)
    (e₁ : ∀ x, x ≤ L 1 → tPair u v (tp L 1 x) = f₁ x)
    (e₂ : ∀ x, x ≤ L 2 → tPair u v (tp L 2 x) = f₂ x)
    (h₀ : ∀ x y, 0 < x → x < L 0 → 0 < y → y < L 0 → f₀ x = f₀ y → x = y)
    (h₁ : ∀ x y, x ≤ L 1 → y ≤ L 1 → f₁ x = f₁ y → x = y)
    (h₂ : ∀ x y, 0 < x → x < L 2 → 0 < y → y < L 2 → f₂ x = f₂ y → x = y)
    (h₀₁ : ∀ x y, 0 < x → x < L 0 → y ≤ L 1 → f₀ x ≠ f₁ y)
    (h₀₂ : ∀ x y, 0 < x → x < L 0 → 0 < y → y < L 2 → f₀ x ≠ f₂ y)
    (h₁₂ : ∀ x y, x ≤ L 1 → 0 < y → y < L 2 → f₁ x ≠ f₂ y) :
    metricDimension (thetaGraph L) = 2 := by
  apply tTwo g (u := u) (v := v)
  intro w z h
  rcases tParts g w with ⟨x,hx,kx,rfl⟩|⟨x,kx,rfl⟩|⟨x,hx,kx,rfl⟩ <;>
    rcases tParts g z with ⟨y,hy,ky,rfl⟩|⟨y,ky,rfl⟩|⟨y,hy,ky,rfl⟩
  · rw [h₀ x y hx kx hy ky (by rwa [e₀ _ kx.le,e₀ _ ky.le] at h)]
  · rw [e₀ _ kx.le,e₁ _ ky] at h; exact (h₀₁ _ _ hx kx ky h).elim
  · rw [e₀ _ kx.le,e₂ _ ky.le] at h; exact (h₀₂ _ _ hx kx hy ky h).elim
  · rw [e₁ _ kx,e₀ _ ky.le] at h; exact (h₀₁ _ _ hy ky kx h.symm).elim
  · rw [h₁ x y kx ky (by rwa [e₁ _ kx,e₁ _ ky] at h)]
  · rw [e₁ _ kx,e₂ _ ky.le] at h; exact (h₁₂ _ _ kx hy ky h).elim
  · rw [e₂ _ kx.le,e₀ _ ky.le] at h; exact (h₀₂ _ _ hy ky hx kx h.symm).elim
  · rw [e₂ _ kx.le,e₁ _ ky] at h; exact (h₁₂ _ _ ky hx kx h.symm).elim
  · rw [h₂ x y hx kx hy ky (by rwa [e₂ _ kx.le,e₂ _ ky.le] at h)]

-- For a < b, use positions p and p+a on the second path, with p = (b-a)/2 rounded down.
def tStrict0 (a b _c p x : ℕ) := (x+p, tVia a (p+a) (b-(p+a)) x)
def tStrict1 (a b _c p x : ℕ) := (min (x-p+(p-x)) (b-x+(p+a)), x-(p+a)+(p+a-x))
def tStrict2 (a b c p x : ℕ) := (tVia c p (p+a) x,tVia c (p+a) (b-(p+a)) x)

lemma tStrictCheck00 (_ha : 1 ≤ a) (_hab : a < b) (_hbc : b ≤ c) (_hp : 2*p+a ≤ b) (_hq : b ≤ 2*p+a+1) :
    ∀ x y, 0 < x → x < a → 0 < y → y < a → tStrict0 a b c p x = tStrict0 a b c p y → x = y := by
  intro x y hx kx hy ky h
  simp only [tStrict0,tVia,Prod.mk.injEq] at h
  omega

lemma tStrictCheck11 (ha : 1 ≤ a) (hab : a < b) (_hbc : b ≤ c) (hp : 2*p+a ≤ b) (hq : b ≤ 2*p+a+1) :
    ∀ x y, x ≤ b → y ≤ b → tStrict1 a b c p x = tStrict1 a b c p y → x = y := by
  intro x y hx hy h
  simp only [tStrict1,Prod.mk.injEq] at h
  omega

lemma tStrictCheck22 (ha : 1 ≤ a) (hab : a < b) (_hbc : b ≤ c) (hp : 2*p+a ≤ b) (hq : b ≤ 2*p+a+1) :
    ∀ x y, 0 < x → x < c → 0 < y → y < c → tStrict2 a b c p x = tStrict2 a b c p y → x = y := by
  intro x y hx kx hy ky h
  simp only [tStrict2,tVia,Prod.mk.injEq] at h
  omega

lemma tStrictCheck01 (ha : 1 ≤ a) (hab : a < b) (_hbc : b ≤ c) (hp : 2*p+a ≤ b) (hq : b ≤ 2*p+a+1) :
    ∀ x y, 0 < x → x < a → y ≤ b → tStrict0 a b c p x ≠ tStrict1 a b c p y := by
  intro x y hx kx hy h
  simp only [tStrict0,tStrict1,tVia,Prod.mk.injEq] at h
  omega

lemma tStrictCheck02 (_ha : 1 ≤ a) (hab : a < b) (hbc : b ≤ c) (hp : 2*p+a ≤ b) (hq : b ≤ 2*p+a+1) :
    ∀ x y, 0 < x → x < a → 0 < y → y < c → tStrict0 a b c p x ≠ tStrict2 a b c p y := by
  intro x y hx kx hy ky h
  simp only [tStrict0,tStrict2,tVia,Prod.mk.injEq] at h
  omega

lemma tStrictCheck12 (ha : 1 ≤ a) (hab : a < b) (hbc : b ≤ c) (hp : 2*p+a ≤ b) (hq : b ≤ 2*p+a+1) :
    ∀ x y, x ≤ b → 0 < y → y < c → tStrict1 a b c p x ≠ tStrict2 a b c p y := by
  intro x y hx hy ky h
  simp only [tStrict1,tStrict2,tVia,Prod.mk.injEq] at h
  omega

lemma tStrict (ha : 1 ≤ a) (hab : a < b) (hbc : b ≤ c) (hp : 2*p+a ≤ b) (hq : b ≤ 2*p+a+1) :
    metricDimension (thetaGraph (thetaLengths a b c)) = 2 := by
  let ls := thetaLengths a b c
  have g : TGood ls := tSorted (by omega) (by omega) (by omega) (by omega)
  have e0 (j : Fin 3) (x : ℕ) (hx : x ≤ ls j) :
      (thetaGraph ls).dist (tp ls j x) (tp ls 1 p) = tVal ls 1 p p (p+a) j x := by
    refine tFormula g ?_ hx ?_ ?_ <;> simp [ls,thetaLengths] <;> omega
  have e1 (j : Fin 3) (x : ℕ) (hx : x ≤ ls j) :
      (thetaGraph ls).dist (tp ls j x) (tp ls 1 (p+a)) = tVal ls 1 (p+a) (p+a) (b-(p+a)) j x := by
    refine tFormula g ?_ hx ?_ ?_ <;> simp [ls,thetaLengths] <;> omega
  refine tByParts g (u := tp ls 1 p) (v := tp ls 1 (p+a))
    (tStrict0 a b c p) (tStrict1 a b c p) (tStrict2 a b c p) ?_ ?_ ?_
    (tStrictCheck00 ha hab hbc hp hq) (tStrictCheck11 ha hab hbc hp hq) (tStrictCheck22 ha hab hbc hp hq)
    (tStrictCheck01 ha hab hbc hp hq) (tStrictCheck02 ha hab hbc hp hq) (tStrictCheck12 ha hab hbc hp hq)
  · intro x hx
    unfold tPair
    rw [e0 _ _ hx,e1 _ _ hx]
    simp [ls,thetaLengths,tVal,tVia,tStrict0] at hx ⊢; omega
  · intro x hx
    unfold tPair
    rw [e0 _ _ hx,e1 _ _ hx]
    simp [ls,thetaLengths,tVal,tDirect,tVia,tStrict1] at hx ⊢; omega
  · intro x hx
    unfold tPair
    rw [e0 _ _ hx,e1 _ _ hx]
    simp [ls,thetaLengths,tVal,tVia,tStrict2] at hx ⊢

-- For a = b outside the exceptions, use position one on each of paths 1 and 2.
def tTied0 (a c x : ℕ) := (tVia a 1 (a-1) x, tVia a 1 (min (c-1) (a+1)) x)
def tTied1 (a c x : ℕ) := (x-1+(1-x), tVia a 1 (min (c-1) (a+1)) x)
def tTied2 (a c x : ℕ) := (tVia c 1 (a-1) x, min (x-1+(1-x)) (c-x+(min (c-1) (a+1))))

lemma tTiedCheck00 (ha : 2 ≤ a) (_hac : a < c) (_hc : c ≠ a+2) :
    ∀ x y, 0 < x → x < a → 0 < y → y < a → tTied0 a c x = tTied0 a c y → x = y := by
  intro x y hx kx hy ky h
  simp only [tTied0,tVia,Prod.mk.injEq] at h
  omega

lemma tTiedCheck11 (ha : 2 ≤ a) (hac : a < c) (_hc : c ≠ a+2) :
    ∀ x y, x ≤ a → y ≤ a → tTied1 a c x = tTied1 a c y → x = y := by
  intro x y hx hy h
  simp only [tTied1,tVia,Prod.mk.injEq] at h
  omega

lemma tTiedCheck22 (ha : 2 ≤ a) (hac : a < c) (_hc : c ≠ a+2) :
    ∀ x y, 0 < x → x < c → 0 < y → y < c → tTied2 a c x = tTied2 a c y → x = y := by
  intro x y hx kx hy ky h
  simp only [tTied2,tVia,Prod.mk.injEq] at h
  omega

lemma tTiedCheck01 (ha : 2 ≤ a) (hac : a < c) (_hc : c ≠ a+2) :
    ∀ x y, 0 < x → x < a → y ≤ a → tTied0 a c x ≠ tTied1 a c y := by
  intro x y hx kx hy h
  simp only [tTied0,tTied1,tVia,Prod.mk.injEq] at h
  omega

lemma tTiedCheck02 (ha : 2 ≤ a) (hac : a < c) (hc : c ≠ a+2) :
    ∀ x y, 0 < x → x < a → 0 < y → y < c → tTied0 a c x ≠ tTied2 a c y := by
  intro x y hx kx hy ky h
  simp only [tTied0,tTied2,tVia,Prod.mk.injEq] at h
  omega

lemma tTiedCheck12 (ha : 2 ≤ a) (hac : a < c) (_hc : c ≠ a+2) :
    ∀ x y, x ≤ a → 0 < y → y < c → tTied1 a c x ≠ tTied2 a c y := by
  intro x y hx hy ky h
  simp only [tTied1,tTied2,tVia,Prod.mk.injEq] at h
  omega

lemma tTied (ha : 2 ≤ a) (hac : a < c) (hc : c ≠ a+2) :
    metricDimension (thetaGraph (thetaLengths a a c)) = 2 := by
  let ls := thetaLengths a a c
  have g : TGood ls := tSorted (by omega) (by omega) (by omega) (by omega)
  have e0 (j : Fin 3) (x : ℕ) (hx : x ≤ ls j) :
      (thetaGraph ls).dist (tp ls j x) (tp ls 1 1) = tVal ls 1 1 1 (a-1) j x := by
    refine tFormula g ?_ hx ?_ ?_ <;> simp [ls,thetaLengths] <;> omega
  have e1 (j : Fin 3) (x : ℕ) (hx : x ≤ ls j) :
      (thetaGraph ls).dist (tp ls j x) (tp ls 2 1) = tVal ls 2 1 1 (min (c-1) (a+1)) j x := by
    refine tFormula g ?_ hx ?_ ?_ <;> simp [ls,thetaLengths] <;> omega
  refine tByParts g (u := tp ls 1 1) (v := tp ls 2 1)
    (tTied0 a c) (tTied1 a c) (tTied2 a c) ?_ ?_ ?_
    (tTiedCheck00 ha hac hc) (tTiedCheck11 ha hac hc) (tTiedCheck22 ha hac hc)
    (tTiedCheck01 ha hac hc) (tTiedCheck02 ha hac hc) (tTiedCheck12 ha hac hc)
  · intro x hx
    unfold tPair
    rw [e0 _ _ hx,e1 _ _ hx]
    simp [ls,thetaLengths,tVal,tVia,tTied0] at hx ⊢
  · intro x hx
    unfold tPair
    rw [e0 _ _ hx,e1 _ _ hx]
    simp [ls,thetaLengths,tVal,tDirect,tVia,tTied1] at hx ⊢; omega
  · intro x hx
    unfold tPair
    rw [e0 _ _ hx,e1 _ _ hx]
    simp [ls,thetaLengths,tVal,tDirect,tVia,tTied2] at hx ⊢; omega
variable {k : Fin 3}
def tClash (u v : ThetaVertex L) : Prop :=
  ∃ w z, w ≠ z ∧ (thetaGraph L).dist w u = (thetaGraph L).dist z u ∧
    (thetaGraph L).dist w v = (thetaGraph L).dist z v

lemma tClashSwap {u v : ThetaVertex L} (h : tClash u v) : tClash v u := by
  obtain ⟨w,z,hn,a,b⟩ := h
  exact ⟨w,z,hn,b,a⟩

lemma tCross (g : TGood L) (hij : j ≠ i) (hp : p ≤ L i) (hx : x ≤ L j)
    (h : p ≤ L i-p+L 0) (h' : L i-p ≤ p+L 0) :
    (thetaGraph L).dist (tp L j x) (tp L i p) = tVia (L j) p (L i-p) x := by
  rw [tFormula g hp hx (min_eq_left h).symm (min_eq_left h').symm]
  simp [tVal,hij]

lemma tOwn (g : TGood L) (hp : p ≤ L i) (hx : x ≤ L i)
    (h : p ≤ L i-p+L 0) (h' : L i-p ≤ p+L 0) :
    (thetaGraph L).dist (tp L i x) (tp L i p) = x-p+(p-x) := by
  rw [tFormula g hp hx (min_eq_left h).symm (min_eq_left h').symm]
  simp only [tVal, ite_true, tDirect, tVia]
  omega

-- For two interior landmarks on different paths, m is half the sum of their lengths.
-- The sign of p+q-m determines which terminal to measure the collision from.
lemma tDiffClash (g : TGood L) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (hp : 0 < p) (hp' : p < L i) (hq : 0 < q) (hq' : q < L j)
    (li : L i ≤ L 0 + 2) (lj : L j ≤ L 0 + 2)
    (hs : L i + L j ≤ 2 * L 0 + 2) (even : L i + L j = 2*m)
    (order : 2*p + L j ≤ 2*q + L i) :
    tClash (tp L i p) (tp L j q) := by
  have lk := g.lo k
  have d₁ := fun x (hx : x ≤ L i) => tOwn g hp'.le hx (by omega) (by omega)
  have d₂ := fun x (hx : x ≤ L i) => tCross g ij hq'.le hx (by omega) (by omega)
  have d₃ := fun x (hx : x ≤ L k) => tCross g ki hp'.le hx (by omega) (by omega)
  have d₄ := fun x (hx : x ≤ L k) => tCross g kj hq'.le hx (by omega) (by omega)
  rcases lt_trichotomy (p+q) m with h|h|h
  · let z := m-(p+q)
    let w := z+2*p
    have hz : z < L k := by unfold z; omega
    have hw : w ≤ L i := by unfold w z; omega
    refine ⟨tp L i w,tp L k z,fun e => ki (tpEq (by unfold z; omega) hz e.symm).1,?_,?_⟩
    · rw [d₁ _ hw,d₃ _ hz.le]
      unfold tVia w z
      omega
    rw [d₂ _ hw,d₄ _ hz.le]
    unfold tVia w z
    omega
  · refine ⟨tp L i (p-1),tp L i (p+1),fun e => ?_,?_,?_⟩
    · have := tpInj (by omega) hp' e
      omega
    · rw [d₁ _ (by omega),d₁ _ hp']
      omega
    rw [d₂ _ (by omega),d₂ _ hp']
    unfold tVia
    omega
  · let z := L k-(p+q-m)
    let w := L j-(p+q-m)-2*(L j-q)
    have hz : z < L k := by unfold z; omega
    have hw : w ≤ L j := by unfold w; omega
    refine ⟨tp L j w,tp L k z,fun e => kj (tpEq (by unfold z; omega) hz e.symm).1,?_,?_⟩
    · rw [tCross g (Ne.symm ij) hp'.le hw (by omega) (by omega),d₃ _ hz.le]
      unfold tVia w z
      omega
    rw [tOwn g hq'.le hw (by omega) (by omega),d₄ _ hz.le]
    unfold tVia w z
    omega

structure TExc (L : TL) : Prop extends TGood L where
  big : 2 ≤ L 0
  mid : L 1 = L 0
  hi : L 2 = L 0 ∨ L 2 = L 0 + 2

lemma teLen (g : TExc L) (i : Fin 3) :
    L i = L 0 ∨ L i = L 0+2 := by
  fin_cases i
  · exact .inl rfl
  · exact .inl g.mid
  exact g.hi

lemma teOther (g : TExc L) (ij : i ≠ j) : L i = L 0 ∨ L j = L 0 := by
  by_cases h : i = 2
  · subst i
    fin_cases j
    · exact .inr rfl
    · exact .inr g.mid
    exact (ij rfl).elim
  fin_cases i
  · exact .inl rfl
  · exact .inl g.mid
  exact (h rfl).elim

lemma teThree (i : Fin 3) : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  revert i
  decide

lemma teSame (g : TExc L) (hp : p ≤ L i) (hq : q ≤ L i)
    (h : (p < L i ∧ q < L i) ∨ (0 < p ∧ 0 < q) ∨ i = 2) :
    tClash (tp L i p) (tp L i q) := by
  obtain ⟨j,k,ji,ki,jk⟩ := teThree i
  have li := teLen g i
  have lj := g.lo j
  have lk := g.lo k
  have big := g.big
  have eq : L i = L 0 ∨ L j = L k := by
    have := teOther g ji
    have := teOther g ki
    omega
  have eq' : i = 2 → L j = L k := by
    intro hi
    subst i
    have aux (z : Fin 3) (hz : z ≠ 2) : L z = L 0 := by
      fin_cases z
      · rfl
      · exact g.mid
      exact (hz rfl).elim
    exact (aux _ ji).trans (aux _ ki).symm
  have aux (x y : ℕ) (hx : x ≤ L j) (hy : y ≤ L k) (p : ℕ) (hp : p ≤ L i)
      (hh : (L j = L k ∧ x = y) ∨ (L i = L 0 ∧
        ((p < L i ∧ x = 1 ∧ y = 1) ∨ (0 < p ∧ x = L j-1 ∧ y = L k-1)))) :
      (thetaGraph L).dist (tp L j x) (tp L i p) = (thetaGraph L).dist (tp L k y) (tp L i p) := by
    rw [tFormula g.toTGood hp hx rfl rfl,tFormula g.toTGood hp hy rfl rfl]
    simp only [tVal, ite_eq_right ji, ite_eq_right ki, tVia]
    rcases hh with ⟨e,rfl⟩|⟨e,h⟩
    · rw [e]
    rw [e] at hp h ⊢
    omega
  by_cases he : L j = L k
  · exact ⟨_,_,fun e => jk (tFirstInj g.toTGood e),
      aux 1 1 (by omega) (by omega) _ hp (.inl ⟨he,rfl⟩),
      aux 1 1 (by omega) (by omega) _ hq (.inl ⟨he,rfl⟩)⟩
  have hl := eq.resolve_right he
  rcases h with h|h|h
  · exact ⟨_,_,fun e => jk (tFirstInj g.toTGood e),
      aux 1 1 (by omega) (by omega) _ hp (.inr ⟨hl,.inl ⟨h.1,rfl,rfl⟩⟩),
      aux 1 1 (by omega) (by omega) _ hq (.inr ⟨hl,.inl ⟨h.2,rfl,rfl⟩⟩)⟩
  · exact ⟨_,_,fun e => jk (tLastInj g.toTGood e),
      aux (L j-1) (L k-1) (by omega) (by omega) _ hp (.inr ⟨hl,.inr ⟨h.1,rfl,rfl⟩⟩),
      aux (L j-1) (L k-1) (by omega) (by omega) _ hq (.inr ⟨hl,.inr ⟨h.2,rfl,rfl⟩⟩)⟩
  exact (he (eq' h)).elim

lemma teEnds (g : TExc L) {u v : ThetaVertex L} (hu : u = tu L ∨ u = tv L)
    (hv : v = tu L ∨ v = tv L) : tClash u v := by
  have rep (x : ThetaVertex L) (hx : x = tu L ∨ x = tv L) :
      ∃ p, p ≤ L 2 ∧ x = tp L 2 p := by
    rcases hx with rfl|rfl
    · exact ⟨0,Nat.zero_le _,(tpZ _ _).symm⟩
    exact ⟨L 2,le_rfl,(tpN (g.pos 2)).symm⟩
  obtain ⟨p,hp,rfl⟩ := rep _ hu
  obtain ⟨q,hq,rfl⟩ := rep _ hv
  exact teSame g hp hq (.inr (.inr rfl))

lemma teOne (g : TExc L) {u v : ThetaVertex L} (hu : u = tu L ∨ u = tv L) :
    tClash u v := by
  obtain ⟨i,x,hx,rfl⟩ := tpAll g.pos v
  rcases Nat.eq_zero_or_pos x with rfl|hz
  · exact teEnds g hu (.inl (tpZ _ _))
  rcases hx.eq_or_lt with rfl|hy
  · exact teEnds g hu (.inr (tpN (g.pos i)))
  rcases hu with rfl|rfl
  · rw [← tpZ L i]
    exact teSame g (Nat.zero_le _) hx (.inl ⟨g.pos i,hy⟩)
  rw [← tpN (g.pos i)]
  exact teSame g le_rfl hx (.inr (.inl ⟨g.pos i,hz⟩))

lemma teAll (g : TExc L) (u v : ThetaVertex L) : tClash u v := by
  obtain ⟨i,p,hp,rfl⟩ := tpAll g.pos u
  obtain ⟨j,q,hq,rfl⟩ := tpAll g.pos v
  rcases Nat.eq_zero_or_pos p with rfl|hp₀
  · exact teOne g (.inl (tpZ _ _))
  rcases Nat.eq_zero_or_pos q with rfl|hq₀
  · exact tClashSwap (teOne g (.inl (tpZ _ _)))
  rcases hp.eq_or_lt with rfl|hp'
  · exact teOne g (.inr (tpN (g.pos i)))
  rcases hq.eq_or_lt with rfl|hq'
  · exact tClashSwap (teOne g (.inr (tpN (g.pos j))))
  by_cases ij : i = j
  · subst i
    exact teSame g hp hq (.inl ⟨hp',hq'⟩)
  have third : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,ki,kj⟩ := third i j
  have li := teLen g i
  have lj := teLen g j
  have hs := teOther g ij
  let m := (L i+L j)/2
  rcases le_total (2*p + L j) (2*q + L i) with h|h
  · exact tDiffClash (m := m) g.toTGood ij ki kj hp₀ hp' hq₀ hq' (by omega)
      (by omega) (by omega) (by unfold m; omega) h
  exact tClashSwap (tDiffClash (m := m) g.toTGood (Ne.symm ij) kj ki hq₀ hq' hp₀ hp'
    (by omega) (by omega) (by omega) (by unfold m; omega) h)

lemma teLower (g : TExc L) : 2 < metricDimension (thetaGraph L) := by
  classical
  obtain ⟨s,hs,he⟩ := tMin g.toTGood
  have := tLower g.toTGood
  by_contra! hn
  obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  obtain ⟨w,z,h,h₁,h₂⟩ := teAll g u v
  obtain ⟨a,ha,ha'⟩ := hs _ _ h
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ha' h₁
  exact ha' h₂

lemma tPrev (h : 0 < x) (k : x < L i) :
    (thetaGraph L).Adj (tp L i x) (tp L i (x-1)) := by
  have hm := tpAdj (show x-1 < L i by omega)
  rw [Nat.sub_add_cancel h] at hm
  exact hm.symm

lemma tBack (g : TGood L) (i : Fin 3) :
    (thetaGraph L).Adj (tv L) (tp L i (L i-1)) := by
  have hp := g.pos i
  have hm := tpAdj (show L i-1 < L i by omega)
  rw [Nat.sub_add_cancel hp,tpN hp] at hm
  exact hm.symm

lemma tAdjInt (h : 0 < x) (k : x < L i) (w : ThetaVertex L) :
    (thetaGraph L).Adj (tp L i x) w ↔ w = tp L i (x-1) ∨ w = tp L i (x+1) := by
  constructor
  · intro hw
    rcases tpEdges hw with ⟨j,y,_,e,rfl⟩|⟨j,y,_,rfl,e⟩
    · obtain ⟨rfl,rfl⟩ := tpEq h k e
      exact .inr rfl
    obtain ⟨rfl,rfl⟩ := tpEq h k e
    exact .inl rfl
  rintro (rfl|rfl)
  · exact tPrev h k
  exact tpAdj k

lemma tAdjU (g : TGood L) (w : ThetaVertex L) :
    (thetaGraph L).Adj (tu L) w ↔ ∃ i, w = tp L i 1 := by
  constructor
  · intro hw
    rcases tpEdges hw with ⟨i,x,hx,e,rfl⟩|⟨i,x,hx,rfl,e⟩
    · rw [← tpZ L i] at e
      rw [← tpInj (Nat.zero_le _) hx.le e]
      exact ⟨i,rfl⟩
    rw [← tpZ L i] at e
    have := tpInj (Nat.zero_le _) hx e
    omega
  rintro ⟨i,rfl⟩
  simpa only [tpZ] using tpAdj (g.pos i)

lemma tAdjV (g : TGood L) (w : ThetaVertex L) :
    (thetaGraph L).Adj (tv L) w ↔ ∃ i, w = tp L i (L i-1) := by
  constructor
  · intro hw
    rcases tpEdges hw with ⟨i,x,hx,e,rfl⟩|⟨i,x,hx,rfl,e⟩
    · rw [← tpN (g.pos i)] at e
      have := tpInj le_rfl hx.le e
      omega
    rw [← tpN (g.pos i)] at e
    have := tpInj le_rfl hx e
    exact ⟨i,by rw [show L i-1 = x by omega]⟩
  rintro ⟨i,rfl⟩
  exact tBack g i

variable {e t z : ℝ}

open Classical in
lemma tRow {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) (v : V) (e z : ℝ) :
    (spectralMatrix G e).mulVec f v = z * f v ↔
    (G.neighborFinset v).card * f v - e * (∑ w ∈ G.neighborFinset v, f w) = z * f v := by
  rw [spectralMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,
    SimpleGraph.degMatrix_mulVec_apply,SimpleGraph.adjMatrix_mulVec_apply,
    SimpleGraph.card_neighborFinset_eq_degree,smul_eq_mul]

lemma tRow3 (f : ThetaVertex L → ℝ) (v : ThetaVertex L) (u : Fin 3 → ThetaVertex L)
    (hu : Function.Injective u) (hv : ∀ w, (thetaGraph L).Adj v w ↔ ∃ i, w = u i)
    (he : e = 1 ∨ e = -1) :
    (spectralMatrix (thetaGraph L) e).mulVec f v = (2-e*t)*f v ↔
    f (u 0) + f (u 1) + f (u 2) = (t+e)*f v := by
  classical
  have hn : (thetaGraph L).neighborFinset v = Finset.univ.image u := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset,hv,Finset.mem_image,Finset.mem_univ,true_and]
    exact exists_congr fun i => eq_comm
  rw [tRow,hn,Finset.card_image_of_injective _ hu,Finset.sum_image hu.injOn,Fin.sum_univ_three]
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  rcases he with rfl|rfl <;> constructor <;> intro h <;> linarith

lemma tRow2 (f : ThetaVertex L → ℝ) (h : 0 < x) (k : x < L i)
    (he : e = 1 ∨ e = -1) :
    (spectralMatrix (thetaGraph L) e).mulVec f (tp L i x) = (2-e*t)*f (tp L i x) ↔
    f (tp L i (x+1)) = t*f (tp L i x) - f (tp L i (x-1)) := by
  classical
  have hn : (thetaGraph L).neighborFinset (tp L i x) = {tp L i (x-1),tp L i (x+1)} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset,tAdjInt h k,Finset.mem_insert,Finset.mem_singleton]
  have hd : tp L i (x-1) ≠ tp L i (x+1) := fun e => by
    have := tpInj (by omega) k e
    omega
  rw [tRow,hn,Finset.card_pair hd, Finset.sum_pair hd, Nat.cast_ofNat]
  rcases he with rfl|rfl <;> constructor <;> intro h' <;> linarith

abbrev tEuc (L : TL) := EuclideanSpace ℝ (ThetaVertex L)

noncomputable def tSpace (L : TL) (e z : ℝ) :=
  Module.End.eigenspace (spectralMatrix (thetaGraph L) e).toEuclideanLin z

lemma tHerm {V : Type} [Fintype V] (G : SimpleGraph V) (e : ℝ) :
    (spectralMatrix G e).IsHermitian := by
  classical
  exact (G.isHermitian_degMatrix ℝ).sub
    ((G.isHermitian_adjMatrix ℝ).smul (show IsSelfAdjoint e from rfl))

lemma tRankAux {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (h : A.IsHermitian) (z : ℝ) :
    A.charpoly.rootMultiplicity z = Module.finrank ℝ (Module.End.eigenspace A.toEuclideanLin z) := by
  have hs := (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).isFinitelySemisimple
  rw [← hs.maxGenEigenspace_eq_eigenspace,LinearMap.finrank_maxGenEigenspace_eq,
      Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.charpoly_toLin]

lemma tRank (L : TL) (e z : ℝ) :
    eigenMultiplicity (thetaGraph L) e z = Module.finrank ℝ (tSpace L e z) :=
  by
    unfold eigenMultiplicity
    have hd : (fun a b : ThetaVertex L => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (ThetaVertex L)) := Subsingleton.elim _ _
    rw [hd]
    exact tRankAux _ (tHerm _ _) z

structure tEqn (L : TL) (e t : ℝ) (f : ThetaVertex L → ℝ) : Prop where
  left : f (tp L 0 1) + f (tp L 1 1) + f (tp L 2 1) = (t+e)*f (tu L)
  right : f (tp L 0 (L 0-1)) + f (tp L 1 (L 1-1)) + f (tp L 2 (L 2-1)) = (t+e)*f (tv L)
  step : ∀ i x, 0 < x → x < L i →
    f (tp L i (x+1)) = t * f (tp L i x) - f (tp L i (x-1))

lemma tMem (g : TGood L) (he : e = 1 ∨ e = -1) (f : tEuc L) :
    f ∈ tSpace L e (2-e*t) ↔ tEqn L e t f.ofLp := by
  have hl := tRow3 (t := t) f.ofLp (tu L) _ (tFirstInj g) (tAdjU g) he
  have hr := tRow3 (t := t) f.ofLp (tv L) _ (tLastInj g) (tAdjV g) he
  rw [tSpace,Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    have row (w : ThetaVertex L) :
        (spectralMatrix (thetaGraph L) e).mulVec f.ofLp w = (2-e*t)*f.ofLp w :=
      congrArg (fun z : tEuc L => z.ofLp w) h
    exact ⟨hl.mp (row _),hr.mp (row _),fun i x h k => (tRow2 _ h k he).mp (row _)⟩
  intro h
  apply PiLp.ext
  intro w
  change (spectralMatrix (thetaGraph L) e).mulVec f.ofLp w = (2-e*t)*f.ofLp w
  rcases w with u|⟨i,k⟩
  · fin_cases u
    · exact hl.mpr h.left
    exact hr.mpr h.right
  rw [← tpS i k]
  exact (tRow2 _ (by omega) (by omega) he).mpr (h.step _ _ (by omega) (by omega))

noncomputable def tF (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => t * tF t (n+1) - tF t n

lemma tFrec (t : ℝ) (n : ℕ) : tF t (n+2) = t*tF t (n+1)-tF t n := by
  rw [tF]

lemma tDet (t : ℝ) (n : ℕ) :
    tF t (n+1)^2 + tF t n ^ 2 - t*tF t n*tF t (n+1) = 1 := by
  induction n with
  | zero => simp [tF]
  | succ n ih =>
    rw [tFrec t n]
    linear_combination ih

lemma tNotEdge (he : e = 1 ∨ e = -1) (n : ℕ) : tF (2*e) (n+1) ≠ 0 := by
  have eq : tF (2*e) (n+1) = e^n * (n+1 : ℝ) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [tF]
    | one => simp [tF]; ring
    | more n h₁ h₂ =>
      rw [tFrec (2*e) (n+1),h₂,h₁]
      push_cast
      rw [pow_succ,pow_succ]
      rcases he with rfl|rfl <;> ring
  rw [eq]
  have h : e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  exact mul_ne_zero (pow_ne_zero _ h) (by positivity)

variable {f : ThetaVertex L → ℝ}

lemma tPath (r : tEqn L e t f) (h : x ≤ L i) :
    f (tp L i x) = tF t x * f (tp L i 1) +
      (tF t (x+1) - t * tF t x) * f (tu L) := by
  induction x using Nat.twoStepInduction with
  | zero => simp [tpZ,tF]
  | one => simp [tF]
  | more n ih jh =>
    rw [r.step i (n+1) (by omega) h,Nat.add_sub_cancel,
      ih (by omega), jh (by omega), tFrec t (n+1),tFrec t n]
    ring

lemma tEndVal (g : TGood L) (r : tEqn L e t f) (i : Fin 3) :
    f (tv L) = tF t (L i) * f (tp L i 1) +
      (tF t (L i+1) - t * tF t (L i)) * f (tu L) := by
  simpa only [tpN (g.pos i)] using tPath r (le_refl (L i))

lemma tLast (g : TGood L) (r : tEqn L e t f) (hu : f (tu L) = 1)
    (hs : tF t (L i) = 0) :
    f (tp L i (L i-1)) = f (tv L) * (t - f (tp L i 1)) := by
  have hp := g.pos i
  have h : tF t (L i+1) = t * tF t (L i) - tF t (L i-1) := by
    cases h' : L i with
    | zero => omega
    | succ n => rw [tFrec t n,Nat.add_sub_cancel]
  rw [tPath r (Nat.sub_le _ _),Nat.sub_add_cancel hp,tEndVal g r i,h,hs,hu]
  ring

-- If the three initial data are arbitrary, two choices with zero left terminal
-- force all paths to be singular. Setting the left terminal to one then forces t = 2e.
lemma tImpossible (g : TGood L) (he : e = 1 ∨ e = -1)
    (h : ∀ u a b : ℝ, ∃ f, tEqn L e t f ∧ f (tu L) = u ∧
        f (tp L 0 1) = a ∧ f (tp L 1 1) = b) : False := by
  obtain ⟨f,r,u,a,b⟩ := h 0 1 0
  have c : f (tp L 2 1) = -1 := by
    have h := r.left
    rw [u,a,b] at h
    linarith
  have h₀ := tEndVal g r 0
  have h₁ := tEndVal g r 1
  have h₂ := tEndVal g r 2
  rw [u,a] at h₀
  rw [u,b] at h₁
  rw [u,c] at h₂
  have s₀ : tF t (L 0) = 0 := by linarith
  have s₂ : tF t (L 2) = 0 := by linarith
  obtain ⟨f',r',u',a',b'⟩ := h 0 0 1
  have h₀' := tEndVal g r' 0
  have h₁' := tEndVal g r' 1
  rw [u',a'] at h₀'
  rw [u',b'] at h₁'
  have s₁ : tF t (L 1) = 0 := by linarith
  obtain ⟨w,rw',uw,aw,bw⟩ := h 1 0 0
  have hne : w (tv L) ≠ 0 := by
    have hdet := tDet t (L 0)
    rw [s₀] at hdet
    rw [tEndVal g rw' 0,s₀,uw]
    intro hz
    simp only [zero_mul,mul_zero,sub_zero,mul_one,zero_add] at hz
    rw [hz] at hdet
    norm_num at hdet
  have hl := rw'.left
  rw [uw,aw,bw] at hl
  have hr := rw'.right
  rw [tLast g rw' uw s₀,tLast g rw' uw s₁,tLast g rw' uw s₂,aw,bw] at hr
  have ht : t = 2*e := by
    apply mul_left_cancel₀ hne
    linear_combination hr + w (tv L) * hl
  rw [ht] at s₀
  have hp := g.pos 0
  exact tNotEdge he (L 0-1) (by rwa [Nat.sub_add_cancel hp])

noncomputable def tData (L : TL) (e z : ℝ) : tSpace L e z →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun f := (f.val.ofLp (tu L), f.val.ofLp (tp L 0 1), f.val.ofLp (tp L 1 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tUnique (g : TGood L) (he : e = 1 ∨ e = -1) :
    Function.Injective (tData L e (2-e*t)) := by
  intro v w h
  have rv := (tMem g he _).mp v.property
  have rw' := (tMem g he _).mp w.property
  change (v.val.ofLp (tu L), v.val.ofLp (tp L 0 1), v.val.ofLp (tp L 1 1)) =
    (w.val.ofLp (tu L), w.val.ofLp (tp L 0 1), w.val.ofLp (tp L 1 1)) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨u,r₀,r₁⟩ := h
  have r (i : Fin 3) : v.val.ofLp (tp L i 1) = w.val.ofLp (tp L i 1) := by
    fin_cases i
    · exact r₀
    · exact r₁
    have hl := rv.left
    rw [u,r₀,r₁] at hl
    change v.val.ofLp (tp L 2 1) = w.val.ofLp (tp L 2 1)
    linarith only [hl,rw'.left]
  apply Subtype.ext
  apply PiLp.ext
  intro z
  obtain ⟨i,x,hx,rfl⟩ := tpAll g.pos z
  rw [tPath rv hx,tPath rw' hx,u,r]

lemma tUpperAux (g : TGood L) (he : e = 1 ∨ e = -1) :
    eigenMultiplicity (thetaGraph L) e (2-e*t) ≤ 2 := by
  rw [tRank]
  have hi := tUnique (t := t) g he
  have hu := LinearMap.finrank_le_finrank_of_injective hi
  have hd : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  by_contra! hc
  have heq : Module.finrank ℝ (tSpace L e (2-e*t)) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi
  apply tImpossible (t := t) g he
  intro u a b
  obtain ⟨w,hw⟩ := hs (u,a,b)
  refine ⟨w.val.ofLp,(tMem g he _).mp w.property,?_⟩
  change (w.val.ofLp (tu L), w.val.ofLp (tp L 0 1), w.val.ofLp (tp L 1 1)) = (u,a,b) at hw
  exact (Prod.mk.inj hw).imp_right fun h => Prod.mk.inj h

lemma tUpper (g : TGood L) (he : e = 1 ∨ e = -1) (z : ℝ) :
    eigenMultiplicity (thetaGraph L) e z ≤ 2 := by
  have h : 2-e*(e*(2-z)) = z := by rcases he with rfl|rfl <;> ring
  simpa only [h] using tUpperAux (t := e*(2-z)) g he

lemma tMax (g : TGood L) (he : e = 1 ∨ e = -1) :
    maxMultiplicity (thetaGraph L) e ≤ 2 ∧
    (maxMultiplicity (thetaGraph L) e = 2 ↔ ∃ z, 2 ≤ eigenMultiplicity (thetaGraph L) e z) := by
  let f := eigenMultiplicity (thetaGraph L) e
  have hb : ∀ y ∈ Set.range f, y ≤ 2 := by
    rintro _ ⟨z,rfl⟩
    exact tUpper g he z
  have ne := Set.range_nonempty f
  have hu := csSup_le ne hb
  change sSup (Set.range f) ≤ 2 ∧ (sSup (Set.range f) = 2 ↔ ∃ z, 2 ≤ f z)
  refine ⟨hu,⟨?_,?_⟩⟩
  · intro h
    obtain ⟨z,hz⟩ := Nat.sSup_mem ne ⟨2,hb⟩
    exact ⟨z,(hz.trans h).ge⟩
  rintro ⟨z,hz⟩
  exact le_antisymm hu (hz.trans (le_csSup ⟨2,hb⟩ ⟨z,rfl⟩))

lemma tTrig (θ : ℝ) (n : ℕ) :
    tF (2 * Real.cos θ) n * Real.sin θ = Real.sin (n * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tF]
  | one => simp [tF]
  | more n ih jh =>
    rw [tFrec,sub_mul,mul_assoc,jh,ih]
    have h₁ : (↑(n+2 : ℕ) : ℝ) * θ = ↑(n+1 : ℕ) * θ + θ := by push_cast; ring
    have h₂ : (n : ℝ) * θ = ↑(n+1 : ℕ) * θ - θ := by push_cast; ring
    rw [h₁,h₂,Real.sin_add,Real.sin_sub]
    ring

lemma tRoot (hm : 2 ≤ m) : ∃ t, tF t m = 0 := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  let θ := Real.pi / m
  have hp : 0 < θ := div_pos Real.pi_pos hm₀
  have hq : θ < Real.pi := div_lt_self Real.pi_pos hm'
  have eq : (m : ℝ) * θ = Real.pi := mul_div_cancel₀ _ hm₀.ne'
  have h := tTrig θ m
  rw [eq,Real.sin_pi] at h
  exact ⟨_,(mul_eq_zero.mp h).resolve_right (Real.sin_pos_of_pos_of_lt_pi hp hq).ne'⟩

noncomputable def tWave (L : TL) (t : ℝ) (s : Fin 3 → ℝ) : ThetaVertex L → ℝ
  | .inl _ => 0
  | .inr ⟨i,k⟩ => tF t (k.val+1) * s i

lemma tWaveVal (s : Fin 3 → ℝ) (hs : ∀ i, tF t (L i) = 0) (hx : x ≤ L i) :
    tWave L t s (tp L i x) = tF t x * s i := by
  rcases Nat.eq_zero_or_pos x with rfl|hp
  · simp [tpZ,tu,tWave,tF]
  rcases hx.eq_or_lt with rfl|hk
  · rw [tpN hp,hs,zero_mul]; rfl
  rw [tpI hp hk]
  simp only [tWave,Nat.sub_add_cancel hp]

lemma tWaveEq (e : ℝ) (s : Fin 3 → ℝ) (hs : s 0 + s 1 + s 2 = 0)
    (hm : 2 ≤ m) (ht : tF t m = 0) (hl : ∀ i, L i = m) :
    tEqn L e t (tWave L t s) := by
  have h (i : Fin 3) : tF t (L i) = 0 := by rw [hl,ht]
  have h₁ (i : Fin 3) : tWave L t s (tp L i 1) = s i := by
    rw [tWaveVal s h (by rw [hl]; omega)]
    simp [tF]
  have h₂ (i : Fin 3) : tWave L t s (tp L i (L i-1)) = tF t (m-1) * s i := by
    rw [tWaveVal s h (Nat.sub_le _ _),hl]
  constructor
  · rw [h₁,h₁,h₁,hs]
    simp [tWave]
  · rw [h₂,h₂,h₂,← mul_add,← mul_add,hs]
    simp [tWave]
  intro i x hx k
  rw [tWaveVal s h k,tWaveVal s h k.le,tWaveVal s h (by omega)]
  cases x with
  | zero => omega
  | succ n => rw [tFrec t n,Nat.add_sub_cancel]; ring

noncomputable def tProj (L : TL) (e z : ℝ) : tSpace L e z →ₗ[ℝ] ℝ × ℝ where
  toFun f := (f.val.ofLp (tp L 0 1), f.val.ofLp (tp L 1 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The sine mode with zero terminal values admits any three amplitudes summing to zero.
lemma tDouble (g : TGood L) (he : e = 1 ∨ e = -1)
    (hm : 2 ≤ m) (hl : ∀ i, L i = m) :
    maxMultiplicity (thetaGraph L) e = 2 := by
  obtain ⟨t,ht⟩ := tRoot hm
  apply (tMax g he).2.mpr
  refine ⟨2-e*t,?_⟩
  rw [tRank]
  have sur : Function.Surjective (tProj L e (2-e*t)) := by
    rintro ⟨u,v⟩
    let s : Fin 3 → ℝ := ![u,v,-(u+v)]
    have hs : s 0 + s 1 + s 2 = 0 := add_neg_cancel _
    let w : tEuc L := WithLp.toLp 2 (tWave L t s)
    have hw : w ∈ tSpace L e (2-e*t) := (tMem g he w).mpr (tWaveEq e s hs hm ht hl)
    refine ⟨⟨w,hw⟩,?_⟩
    change (tWave L t s (tp L 0 1), tWave L t s (tp L 1 1)) = (u,v)
    have h (i : Fin 3) : tF t (L i) = 0 := by rw [hl,ht]
    rw [tWaveVal s h (g.pos 0),tWaveVal s h (g.pos 1)]
    simp [tF,s]
  have hr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  exact hr.symm.le.trans (LinearMap.finrank_le_finrank_of_surjective sur)

lemma tOrdinary (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hb : 2 ≤ b)
    (hne : ¬ (a = b ∧ (c = a ∨ c = a+2))) :
    metricDimension (thetaGraph (thetaLengths a b c)) = 2 := by
  rcases hab.eq_or_lt with rfl|h
  · exact tTied hb (by omega) (by omega)
  exact tStrict (p := (b-a)/2) ha h hbc (by omega) (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro m hm equal shifted e he
    have g : TExc (thetaLengths m m m) :=
      ⟨tSorted (by omega) le_rfl le_rfl hm,hm,rfl,.inl rfl⟩
    have h : TExc (thetaLengths m m (m+2)) :=
      ⟨tSorted (by omega) le_rfl (by omega) hm,hm,rfl,.inr rfl⟩
    exact ⟨ne_of_lt (lt_of_le_of_lt (tMax g.toTGood he).1 (teLower g)),
      ne_of_lt (lt_of_le_of_lt (tMax h.toTGood he).1 (teLower h)),
      tDouble g.toTGood he hm (by intro i; fin_cases i <;> rfl)⟩
  intro a b c ha hab hbc hb hne G e he
  dsimp only [G]
  rw [tOrdinary ha hab hbc hb hne]
  exact (tMax (tSorted ha hab hbc hb) he).2
