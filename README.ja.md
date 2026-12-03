# Residual Verification（残余検証）

[English](README.md) | 日本語

**残余検証の形式理論：境界型と保存則によるレビュー義務の健全な局所化**  
*(Formal Foundations of Residual Verification: Sound Localization of Review Obligations via Boundary Types and Conservation Laws)*

実アプリケーション全体の 100% 全自動証明を要求するのでも、健全性保証のないヒューリスティクスに頼るのでもなく、**機械で証明できた分を論理的に引き算し、人間や下流ソルバが確認すべき最小の残余チェックリスト `Γ`（`Cert holds Γ P`：盲点ゼロのレビュー十分性）を導出・局所化する**——この枠組みを **残余検証（Residual Verification）** と呼びます。

本リポジトリは、特定のプログラミング言語に依存しない残余検証の基礎理論を Lean 4 コアのみ（**外部ライブラリ依存ゼロ・`sorry` ゼロ・独自公理ゼロ**）で形式化したものです。

---

## 3つの数理的支柱

1. **段階的証拠と CEGAR `SAVEPOINT` 代数（`Residual/Algebra`）**
   - 同値変換（`.exact Δ`）・静的過近似（`.approx Δ`）・反証（`.refuted`）を単一の `Tool` 型に統合。
   - 直列合成 `Tool.comp` は厳密ツール上でモノイドを成しつつ、`.approx` の下流で出た反証を偽警報にせず自動的にロールバック（CEGAR）します。
   - 非巡回モジュールグラフ（`ModuleDAG`, `ModularExtractor`）上の仕様抽出により、AI 等がモジュール分割や実装書き換えを行っても、抽出仕様と残余義務 `(Spec, Γ)` が増えなければ**人間の再レビューゼロ**で全体の `Goal` が保たれます。

2. **2ビット境界計算と単一論理関係（`Residual/Kernel/Boundary.lean`）**
   - タグ×モジュールごとの2ビット境界ポリシー（`canIntro`, `canElim`）と1本の二項論理関係（`fundamental_theorem`）から、以下を一斉に導出します：
     - ペア・不変リストのパラメトリシティ（`free_theorem_pair_identity`, `free_theorem_list_naturality`）
     - Positive Seal の不変条件保護（動的ガード `trySeal` と入力不変条件 `EnvBoxValid` つき `wrap` の両対応）
     - Negative Seal の高階非干渉性と選択的情報開示（`secret_cannot_leak_to_int`, `declassification_noninterference`）
     - 異なる表現型を跨ぐ Bi-Sealed ADT の表現独立性（`bisealed_adt_representation_independence`, `money_cross_type_rep_independence`）

3. **自然数ポテンシャルの保存則（`Residual/Kernel/{Affine,Effect}.lean`, `Residual/Bridge/SealLocalizer.lean`）**
   - 重い線形論理や並行分離論理を持ち込まず、加法的な `Nat` の保存則へ帰着させて `omega` で検証します：
     - **トークン質量保存則（`Affine`）**：`Copy` 型は質量 `0`（`copy_has_zero_mass`）のため自由な複製・クロージャ捕捉を許しつつ、`Once` 値の二重消費を `valToks + tr.count ≤ tokenMass` で防止。
     - **シャッフルモノイド上のリソース保存則（`Effect`）**：任意の並行インターリーブ・失敗・キャンセルの下でリークゼロ（`Balanced`）と獲得前解放ゼロ（`PrefixSafe`）を保証。
     - **AST レビュー質量の分割保存則（`SealLocalizer`）**：`shallowSize + residualGateCost = astSize` により、Positive Seal 局所化がコスト単調な `.approx` `Localizer` となることを証明。

---

## ディレクトリ構造と `import` 規則

各層の責務は Lean の `import` 依存関係そのものによって強制されています：

```text
Residual.lean                     -- ルート集約 import
Residual/
├── Algebra/                      -- [1. 契約・代数層] 特定言語に非依存な検証器インターフェース
│   ├── Cert.lean                 -- Cert, ExactCert, Stratum ([P]/[S]/[T]/[E]), totalCost, dedup
│   ├── Tool.lean                 -- Verdict (exact | approx | refuted), Tool.comp (CEGAR), Localizer
│   └── SpecGraph.lean            -- SoundExtractor, ModuleDAG, ModularExtractor, ファイバー不変性
│
├── Kernel/                       -- [2. 原理コア層] 全ファイル「内部 import ゼロ」の独立ミクロ計算体系
│   ├── RefTy.lean                -- Shape × List Ref 直交精製型
│   ├── Boundary.lean             -- 単一モジュール全域多相コア + 2-bit Policy + trySeal + EnvBoxValid
│   ├── Affine.lean               -- Copy (質量0) vs. Once (質量1) トークン質量保存則
│   └── Effect.lean               -- 5プリミティブ構造化並行性・シャッフルモノイド保存則
│
├── Bridge/                       -- [3. 接続層] Kernel が Algebra の契約を満たすことの証明
│   ├── SealLocalizer.lean        -- Boundary → Algebra.Tool (astSize_partition + .approx sealLocalizer)
│   ├── ModularBoundary.lean      -- Boundary × Algebra.SpecGraph (DAG リンク + トポロジ非干渉導出)
│   └── TwoStageEffect.lean       -- RefTy/Effect → Cert + 2段階 Boundary × Effect 合成
│
└── Audit/                        -- [4. 反例・シナリオ層] 仮定の必要性を示す機械検証済み反例と回帰シナリオ
    ├── AlgebraCounterexamples.lean -- CEGAR 偽警報、SAVEPOINT 非結合、局所義務の破綻、ダイヤモンド重複
    ├── KernelCounterexamples.lean  -- Flat RefTy、open intro、消去可能負シール、Array.isArray、Once捕捉、InterruptibleExec
    └── Scenarios.lean              -- 具体シナリオ（trySeal, EnvBoxValid addPos, ModuleDAG, CEGAR, FSM）
```

---

## 信頼境界（`[P] / [S] / [T] / [E]`）と意図的な Non-Goals

- **`[P]` Platform (TCB)**：Lean 4 カーネル、対象言語のエラボレータ（純粋全域サブセットの強制）、および `Effect.Exec` を満たす構造化並行ランタイム（中断不能な `release` と `par` の後始末待機）。
- **`[S]` Specification**：抽出された `Spec` が人間のビジネス意図 `Goal` を含意すること。
- **`[T]` Testing / Analysis**：過近似解析・有限網羅検査・反証器（`Tool.comp` が健全に合成）。
- **`[E]` External**：外部 I/O 契約（`effectExternalCert_dedup` により宣言リストへ還元）。

### 意図的にスコープ外としていること（Non-Goals）

- **単一の巨大言語への統合は行わない**：`Boundary`・`Affine`・`Effect` はモノリス化を防ぐため、内部 `import` ゼロの直交する最小コアとして分離しています。
- **`Kernel/Boundary.lean` に一般再帰・可変状態・例外・実行時型検査（`typeof` / `Array.isArray`）を入れない**：パラメトリシティは全域性とリフレクション不在に依存します。純粋コードをこの部分体系に閉じ込める検査は下流の対象言語コンパイラ側の責務です。

---

## ビルド方法

Nix を使用する場合：

```bash
nix develop --command lake build
```

Lean 4 / Lake がインストール済みの場合：

```bash
lake build
```

## ライセンス

[MIT](LICENSE)
