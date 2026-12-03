# Residual Verification（残余検証）

[English](README.md) | 日本語

**残余検証の形式理論：境界型と保存則によるレビュー義務の健全な局所化**  
*(Formal Foundations of Residual Verification: Sound Localization of Review Obligations via Boundary Types and Conservation Laws)*

実アプリケーション全体の 100% 全自動証明を要求するのでも、健全性保証のないヒューリスティクスに頼るのでもなく、**機械で証明できた分を論理的に引き算し、人間や下流ソルバが確認すべき有限かつ盲点ゼロの残余チェックリスト `Γ`（`Cert holds Γ P`：レビュー十分性）を導出・局所化する**——この枠組みを **残余検証（Residual Verification）** と呼びます。

本リポジトリは、特定のプログラミング言語に依存しない残余検証の基礎理論を Lean 4 コアのみ（**外部ライブラリ依存ゼロ・`sorry` ゼロ・独自公理ゼロ**）で形式化したものです。

---

## 3つの数理的支柱

1. **段階的証拠と `SAVEPOINT` ロールバック代数（`Residual/Algebra`）**
   - 同値変換（`.exact Δ`）・静的過近似（`.approx Δ`）・反証（`.refuted`）を単一の `Tool` 型に統合。
   - 直列合成 `Tool.comp` は厳密ツール上でモノイドを成しつつ、`.approx` の下流で出た反証を偽警報にせず自動的に元の義務へロールバック（`SAVEPOINT` 意味論）します。
   - 非巡回モジュールグラフ（`ModuleDAG`, `ModularExtractor`）上の仕様抽出により、モジュール分割や実装書き換えを行っても、抽出仕様と残余義務 `(Spec, Γ)` が増えなければ**人間の再レビューゼロ**で全体の `Goal` が保たれます。

2. **2ビット境界計算と二項関係分離リンク（`Residual/Kernel/Boundary.lean`, `Residual/Bridge/ModularBoundary.lean`）**
   - 言語非依存プリミティブ署名（`PrimSig`：基底型・リテラル・1/2 引数の全域演算および述語）とタグ×モジュールごとの2ビット境界ポリシー（`canIntro`, `canElim`）、そして1本の二項論理関係（`fundamental_theorem`）から、以下を一斉に導出します：
     - ペア・不変リスト・抽象型のパラメトリシティ（`free_theorem_pair_identity`, `free_theorem_list_naturality`, `free_theorem_abstract_rep_independence`）
     - Positive Seal の不変条件保護——多ブランド族（`PosBoxRelFamily`, `positive_seal_family_open`）と単一ブランド特化（`positive_seal_open`）の両方に対応し、動的ガード `trySeal` と入力不変条件 `EnvBoxValidFamily` / `EnvBoxValid` つき `wrap` を統一的に扱います
     - Negative Seal の高階非干渉性と選択的情報開示（`secret_cannot_leak_to_int`, `declassification_noninterference`）
     - 同一キャリア型上の Bi-Sealed ADT の表現独立性（`bisealed_adt_representation_independence`）
   - さらにこれを非巡回モジュールグラフ上の二項関係リンク定理（`evalDAG_rel`）へ持ち上げることで、Positive Seal の分割検証（多ブランド `dag_multi_positive_seal_cert` および単一ブランド `dag_positive_seal_cert`）、リンク済みマルチモジュール出力に対する Negative Seal 非干渉（`dag_negative_seal_noninterference`）、および下流クライアントの再検証ゼロでの Bi-Sealed ADT モジュール差し替え（`dag_bisealed_refactor_cert`）を単一のエンジンから導出します。

3. **自然数の保存則と構文コスト分割恒等式（`Residual/Kernel/{Affine,Effect}.lean`, `Residual/Bridge/SealLocalizer.lean`）**
   - 重い線形論理や並行分離論理を持ち込まず、加法的な `Nat` の関係式へ帰着させて `omega` で検証します：
     - **トークン質量保存則（`Affine`）**：`Copy` 型は質量 `0`（`copy_has_zero_mass`）のため自由な複製・クロージャ捕捉を許しつつ、`Once` 値の二重消費を評価ステップ上の保存則 `valToks + tr.count ≤ tokenMass` で防止。
     - **シャッフルモノイド上のリソース保存則（`Effect`）**：任意の並行インターリーブ・失敗・キャンセルの下でリークゼロ（`Balanced`）と獲得前解放ゼロ（`PrefixSafe`）を保証。
     - **構文的 AST ノード数の分割恒等式（`SealLocalizer`）**：`shallowSize + residualGateCost = astSize` により、Positive Seal 局所化で対象外となる構文ノード数と残余ゲートノード数を過不足なく会計し、コスト単調な `.approx` `Localizer` を構成。

---

## ディレクトリ構造とレイヤ規約

本ライブラリは `import` 規約に従う4層で構成されています（`Kernel/*` は内部 `import` ゼロ、`RefTy` と `Affine` は人工的なラッパーを置かず `Kernel/` 内で完結しています）：

```text
Residual.lean                     -- ルート集約 import
Residual/
├── Algebra/                      -- [1. 契約・代数層] 特定言語に非依存な検証器インターフェース
│   ├── Cert.lean                 -- Cert, ExactCert, Stratum ([P]/[S]/[T]/[E]), totalCost, dedup
│   ├── Tool.lean                 -- Verdict (exact | approx | refuted), Tool.comp, Localizer
│   └── SpecGraph.lean            -- SoundExtractor, ModuleDAG, ModularExtractor, ファイバー不変性
│
├── Kernel/                       -- [2. 原理コア層] 全ファイル「内部 import ゼロ」の独立ミクロ計算体系
│   ├── RefTy.lean                -- Shape × List Ref 直交精製型
│   ├── Boundary.lean             -- 単一モジュール全域多相コア + PrimSig + 2-bit Policy + 多ブランド Positive Seal
│   ├── Affine.lean               -- Copy (質量0) vs. Once (質量1) トークン質量保存則
│   └── Effect.lean               -- 5プリミティブ構造化並行性・シャッフルモノイド保存則
│
├── Bridge/                       -- [3. 接続層] Boundary / Effect と Algebra の接続
│   ├── SealLocalizer.lean        -- Boundary → Algebra.Tool (astSize_partition + 多ブランドゲート + sealLocalizer)
│   ├── ModularBoundary.lean      -- 二項関係 DAG リンク (evalDAG_rel: 多/単正シール・負シール・ADT 差替)
│   └── EffectBridge.lean         -- Effect → Cert + パラメトリック・ケイパビリティ Effect 構築
│
└── Audit/                        -- [4. 反例・シナリオ層] 仮定と反例の対応表に基づく機械検証済み反例とシナリオ
    ├── AlgebraCounterexamples.lean -- Algebra 層の仮定と反例の対応検証
    ├── KernelCounterexamples.lean  -- Kernel 層の単一仮定除去（single-hypothesis-drop）反例集
    ├── BridgeCounterexamples.lean  -- Bridge 層の単一仮定除去反例および非拡張例
    └── Scenarios.lean              -- 具体シナリオ（trySeal, addPos, 2ブランド PrimSig DAG, 正/負/ADT DAG, FSM）
```

---

## 信頼境界（`[P] / [S] / [T] / [E]`）、Non-Goals と現時点の制限

- **`[P]` Platform (TCB)**：Lean 4 カーネル、対象言語のエラボレータ（モジュール名 `BoundaryMod.modName` の真正性保証と純粋全域サブセットの強制）、および `Effect.Exec` を満たす構造化並行ランタイム（中断不能な `release` と `par` の後始末待機）。
- **`[S]` Specification**：抽出された `Spec` が人間のビジネス意図 `Goal` を含意すること。
- **`[T]` Testing / Analysis**：過近似解析・有限網羅検査・反証器（`Tool.comp` が健全に合成）。
- **`[E]` External**：外部 I/O 契約（`effectExternalCert_dedup` により宣言リストへ還元）。

### 意図的な Non-Goals

- **単一の巨大言語への統合は行わない**：`Boundary`・`Affine`・`Effect` はモノリス化を防ぐため、内部 `import` ゼロの直交する最小コアとして分離しています。
- **`Kernel/Boundary.lean` に一般再帰・可変状態・例外・実行時型検査（`typeof` / `Array.isArray`）を入れない**：パラメトリシティは全域性とリフレクション不在に依存します。純粋コードをこの部分体系に閉じ込める検査は下流の対象言語コンパイラ側の責務です。

### 現時点のスコープ制限（Current Limitations）

- **`.box tag τ` におけるキャリア型 `τ` の露出**：`.box tag τ` は公開されたキャリア型 `τ` 上の不変条件・内部エンコーディングを隠蔽します（`bisealed_adt_representation_independence`, `dag_bisealed_refactor_cert`）。異なるキャリア型（`Int × Int` と `Int` など）をモジュール境界越しに隠蔽するには抽象型メンバ（存在型モジュール）への拡張が必要です（異型キャリア間の表現独立性自体は `.tvar` パラメトリシティによる `free_theorem_abstract_rep_independence` で扱っています）。
- **`wrap` ゲートの分岐条件非感応性**：`OwnerGatesValid` および `OwnerGatesValidFamily` は `wrap` サイトに入力環境不変条件 `EnvBoxValid` / `EnvBoxValidFamily` を渡す（`Pos + Pos → Pos` 等を検証可能にする）一方、外側の `ite` / `caseSum` の分岐条件は引き継ぎません。そのため `ite` でガードした `wrap x` は証明不能な開いたゲート（`∀ x, P x`）を残余として残し（`branch_guarded_wrap_leaves_residual_gate`）、到達不能な閉じたゲートを下流の反証器が棄却した場合には `.exact [wholeTerm]` へロールバックします（`dead_code_approx_rollback`）。動的条件分岐を伴うスマートコンストラクタは `trySeal`（`trySeal_smart_constructor_discharged`）で表現します。
- **`Localizer` の単一ブランド特化**：`sealLocalizer` は単一ブランド `SealObl` に対する `Algebra.Localizer` の実例です。多ブランド側では AST 質量分割恒等式（`astSize_partition_family`）と汎用 DAG 抽出器（`gateExtractor` / `multiBoundaryExtractor`）を直接証明しており、多ブランド版 `Localizer` ラッパーは設けていません。

---

## ビルド方法

Nix を使用する場合：

```bash
nix develop --command lake build
```

Lean 4 / Lake がインストール済みの場合（`lean-toolchain` でバージョン固定）：

```bash
lake build
```

## ライセンス

[MIT](LICENSE)
