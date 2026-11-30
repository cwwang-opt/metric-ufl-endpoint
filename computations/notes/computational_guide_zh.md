# 一般度量 UFL 的計算說明

本說明記載驗證程式的參數、輸入格式及實例族。所引章節與式號沿用這些實驗最初使用的研究稿。程式給出有限實例證書、代數檢查及診斷資料；一般位元複雜度的論證請查閱研究論文本身。

## 重跑

在解壓縮後的目錄執行下列命令。基本檢查只使用 Python 標準函式庫，作者環境的 Python 版本為 3.13.2。

```powershell
python reproduce.py
python checks/compressed_endpoint.py --check
python checks/certified_corpus.py --cases 16 --seed 10280000
```

`reproduce.py --verbose` 會列出每項測試的原始結果。完整長程驗算的種子範圍、實際計數及重跑方式見 `records/RESULTS.md`。耗時會隨硬體及背景負載改變。程式使用有理數證書時以精確分數或整數交叉乘法核對。採用雙精度的反例搜尋另列。

## 如何查核主要步驟

| 檔案 | 可直接核對的內容 |
|---|---|
| `checks/check_finite_augmentation.py` | 在小度量上枚舉起始開設集合、同分比值的不同選擇，以及顧客分數指派成本分割的所有頂點，以有理不等式檢驗第 2 節。 |
| `checks/finite_greedy_path.smt2` | 以逐段攤銷的另一種推導檢查式 (1)。Z3 Spacer 檢查任意長度的抽象事件序列，涵蓋平手、免費設施與零額度。原問題到抽象序列的映射、有限和與對數不等式詳見 `notes/finite_greedy_path.md`。 |
| `checks/check_grid.py` | 涵蓋價格相差許多數量級、截斷臨界值、極小正開設量和非極點指派的格點預處理。 |
| `checks/check_single_pivot.py`、`checks/check_completion.py` | 直接枚舉小格點的可達動作，核對各設施的質量、邊際、終端按費用補全及備援距離。 |
| `checks/end_to_end.py` | 逐副本的完整流程。預設採用粗格點，逐一固定實體刪除位元、追蹤原副本、補全、增廣，並核對小規模整數最優值和 LP。 |
| `checks/compressed_endpoint.py` | 將同一設施中對各顧客具有相同存留狀態的副本合併計數。預設使用定理格點與時計參數，每步確定各類的整數存留數，並報告該動作涵蓋的非定值伯努利變數總數與尾項區間寬度。程式另列實際步數、名義步數及是否已取得提前停止的有理證書。 |
| `checks/certified_corpus.py` | 產生不同開設費與分數開設量的實例。每個實例均有可行自然 LP 原始解及等值對偶解，另枚舉所有設施子集求整數最優值。使用定理格點並逐例核對輸出／LP。 |
| `checks/metric_corpus.py` | 以不同尺度的最短路、樹、平面距離和相連六循環，涵蓋不滿足第 9 節總距離條件的情形。對給定的最近一單位指派選擇對偶價值 \(a_j\)，以 \(f_i=\sum_j(a_j-d_{ij})_+\) 產生站費，逐例驗證原始及對偶目標相等，並計算所有整數開設成本。 |
| `checks/projective_stress.py` | 在有限射影平面上選取兩兩相異的費用並逐步執行取整。每個較早步驟用有理上界證明嚴格未達式 (2)，成功步驟用有理下界證明達標。階數為七時，至少需開六站才可能達標。 |
| `checks/oracle_checks.py`、`checks/conditional_checks.py`、`checks/group_drift.py` | 小型逐分支漂移搜尋、精確條件期望與較大格點的群組化漂移檢查。不同測試的誤差模型見執行紀錄。 |
| `checks/check_gap_family.py` | 取整數 \(r\) 的固定基數子集族，精確算出最優開設數、LP 整數間隙及 \(\rho\) 的有理夾界。獨立從初始球補全的 \(r\) 站重跑增廣，檢驗是否回到相同最優值。 |
| `checks/pipage_certificate.py` | 直接檢驗第 9 節的總距離條件，並用成對取整及空球乘積證書求開設集合。 |
| `checks/endpoint_scalar.smt2`、`checks/three_facility.smt2` | 檢驗有限步餘量與三設施推導中的多項式次序關係。有限序列歸納與指數 Taylor 餘項在隨附說明中給出。 |
| `checks/rounding_algebra.smt2` | 對所有實數變數檢驗十項局部代數結論，涵蓋逐座標格點費用界、樞紐在內及在外的單步勢能變化、誤判保留門檻的代價、時鐘導數、終端修正項與誤差總預算。積分導數界與平均漂移引理作為手稿的數學輸入。 |

單一實例可使用以下格式。每列 `client_distance` 對應一位顧客，每欄對應一個設施。可另外提供 `y` 與 `x`。輸入有理數請使用整數或字串。三站例的 LP 最優值為 \(6\)，整數最優值為 \(27/4\)。

```json
{
  "opening_cost": [2, "9/4", "7/4"],
  "site_distance": [[0,2,2],[2,0,2],[2,2,0]],
  "client_distance": [[1,1,3],[1,3,1],[3,1,1]]
}
```

存為 `instance.json` 後，執行 `python checks/compressed_endpoint.py --input instance.json --steps 6`。對至多四個設施，逐例驅動程式可用單元頂點求精確自然 LP。對更大實例，驅動程式接受外部提供的可行有理解。要用輸出／LP 作為該實例近似比的證書，還需要證明比較解最優或另外給出有效下界。程式列出的步數上限只約束該次示範。若沒有提前證書且尚未走完名義時程，輸出標記為部分軌跡。

## 困難實例族的整條增廣路徑

研究稿第 8 節的對稱 LP 解在每站開 \(1/r\)。每顆半徑一的球正好含有對應子集的 \(r\) 個候選設施。任何極大不交球族都恰好含 \(r\) 顆球，因為若尚餘至少 \(r\) 個設施，必有一個完整子集可再加入。補全故開 \(r\) 站。每客平均開設成本與 LP 相同，而未覆蓋比例至多 \((1-1/r)^r<1/e\)，所以可以在首次樞紐更新前通過式 (2)。這裡分析的是允許立即使用證書的版本，範例驅動程式以 `--minimum-steps 0` 選用。

在已有 \(s\) 站時，任一新站另外覆蓋 \(\binom{m-s-1}{r-1}\) 位顧客。該數隨 \(s\) 不增。將開第 \(r\) 站的收益除以顧客數，得到

\[
\frac{2}{r}\frac{\binom{m-r}{r-1}}{\binom{m-1}{r-1}}
=\frac{2}{r}\prod_{h=0}^{r-2}\left(1-\frac{r-1}{r^2-1-h}\right)
\ge\frac{2}{r}(1-1/r)^{r-1}>\frac{2}{er}>\frac{c_r}{r}.
\]

因此直到第 \(r\) 站為止，每一次開設都使總成本下降。從 \(r\) 站開始，貪婪法取到下一站收益首次不高於開設費的位置，即取得整數全域最優值。這也說明研究稿表中趨近 \(\rho\) 的比值來自 LP 間隙，在整族實例上都能取回整數最優解。利用對稱性可以重現這條路徑，省去展開所有顧客子集的成本。

## 射影平面族需要的樞紐數

在另一批使用七階以下射影平面的壓力測試中，所有客戶的初始半徑均為一。第一個樞紐出現後，所有客戶距某一已開站至多三，補全程序不再另開站，之後每個樞紐至多增加一站。更一般地，對階數為質數 \(q\) 的同一族，記 \(n=q^2+q+1\)。任意 \(k\ge1\) 站至多覆蓋 \(1+kq\) 條線，因為除第一個點外，每個點至少與已選點共用一條線。其連線費至少為 \(n+2(n-1-kq)\)。本族有 \(C_*=n\)、\(F_*=O(1/q)\) 及 \(\eta=1/[1000(n+1)]\)。代入式 (2) 可得要通過基礎成本界，所需站數至少為 \((1-1/e)q-O(1)\)。因此這個取整流程在此族上所需的非空樞紐數可以任意大。

## 既有結果與使用的外部引理

2026 年 10 月 6 日公開的 \(k\)-median 預印本處理每個固定的正誤差。10 月 7 日，Ola Svensson 已公開指出與 UFL 整條權衡曲線的關係。10 月 22 日的 Byrka 等人初稿及 11 月 5 日修訂稿在第 1.3 節具體記載一般開設費的 \(\rho+\varepsilon\) 形式，並說明非均一開設費需要取整內部的性質。主稿的有限規模餘量與對精度倒數亦為多項式的建構，是本次要另外檢驗的主張。[純量證書來源](https://doi.org/10.83295/by6r-muem)、[Svensson 原貼文](https://x.com/AlgoSvensson/status/2107739490349420894)、[Byrka 等人初稿](https://arxiv.org/html/2610.31229v1#S1.SS3)、[修訂稿](https://arxiv.org/html/2610.31229v2#S1.SS3)。

有限步推導沿用經典的成本縮放與貪婪增廣。Charikar 與 Guha 引理 4.2 的證明保留連線成本差的有限和，隨後採用對數上界。另可對照 Vygen 引理 4.6、Swamy 與 Shmoys 引理 6.4、6.5，以及 2026 年 11 月配額設施選址預印本的附錄 C.3 式 (23)。主稿第 2 節從仍保留每一段的時點求界。[Charikar 與 Guha](https://doi.org/10.1137/S0097539701398594)、[Vygen](https://www.dm.uni-bonn.de/~vygen/files/fl.pdf#page=26)、[Swamy 與 Shmoys](https://people.orie.cornell.edu/shmoys/pdf/SwamyShmoys08.pdf)、[配額設施選址附錄](https://arxiv.org/html/2611.18262#A3.SS3)。

外部取整引理列出有限索引、來源與目標的邊際、幾何不等式及二階矩條件。可於原預印本及其補充材料中查得。[The Approximation Threshold for Metric k-Median](https://doi.org/10.83295/by6r-muem)

取得上列預印本補充材料中 `build/sections/certificates.tex` 的原始位元組，即可從兩張原表重算各項。已驗證輸入的 SHA-256 為 `16f916e6a2ccecb481a75e673d43c721953b991b7fe942c579480be0dba88f0a`。

```powershell
python checks/verify_scalar_appendix.py certificates.tex
python reproduce.py --appendix certificates.tex
```

三設施的第二套驗證另外使用 SciPy 的線性規劃器提議分布，接著以有理數核對每項不等式。該證明及不需數值求解器的閉式分布見 `notes/three_facility_gap.md`。
