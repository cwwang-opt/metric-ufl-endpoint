# 一般度量 UFL 的端點與有限步貪婪增廣

查核日為 2026 年 11 月 28 日。以下用 \(\rho\) 表示方程 \(\rho=1+2e^{-\rho}\) 的正解，\(m\) 為候選設施數。這是供論證歸屬使用的定向檢索紀錄，未涵蓋未公開工作。

## 一般非均一開設費的端點

| 日期 | 已核對的內容 |
|---|---|
| 2025 年 6 月 | Cohen-Addad 等的 STOC 論文，第 3 頁，明歸功於 Mahdian 等的條件命題。若有精確的 \(1+2/e\) LMP 保證，便有精確的 \(\rho\) UFL 近似。該文在此段並未建立此前提。[論文](https://people.idsia.ch/~grandoni/Pubblicazioni/CGLSS25stoc.pdf) |
| 2026 年 10 月 6 日 | 《The Approximation Threshold for Metric k-Median》預印本內載日期為 9 月 24 日，DataCite 的發行及公開日期為 10 月 6 日。引言對一般度量 \(k\)-median 定義因子為可達比值的下確界，明說其結果不主張端點取到。其演算法對每個固定 \(\varepsilon>0\) 為多項式時間，容許次方依賴精度。[DOI 登錄](https://api.datacite.org/dois/10.83295/by6r-muem)；[作者原稿](https://doi.org/10.83295/by6r-muem) |
| 2026 年 10 月 7 日 | Ola Svensson 的公開貼文把 該預印本的結果解讀為可得整條 UFL 的最佳雙因子曲線。已核對的貼文文字沒有明訂精度量詞、有限設施餘量或精確端點的時間界。附圖未獨立讀取。[原貼](https://x.com/AlgoSvensson/status/2107739490349420894)；[可核對的文字索引](https://teapaw.org/AlgoSvensson) |
| 2026 年 10 月 22 日、11 月 5 日 | Byrka、Guo、Hu、Li、Shin、Vajanopath、Wan 與 Wang 在兩個版本的 §1.3 均明說一般非均一費用 UFL 可得 \(\rho+\varepsilon\)，藉由保留設施開設邊際機率。黑箱從 \(k\)-median 歸約本身適用於開設費相等情形。文中把此前提稱為 上述預印本所聲稱的結果。該文的歐氏 UFL 定理有額外幾何假設。[首版](https://arxiv.org/html/2610.31229v1#S1.SS3)；[修訂版](https://arxiv.org/html/2610.31229v2#S1.SS3) |

Guha 與 Khuller 的原始論文在推論 4.1 明載連線距離只取 \(1,3\) 的特殊情況。Byrka 與 Aardal 在 §3.1 明載一類 regular 分數最優解的 UFL 配比。這兩類先例宜與一般輸入的爭點一併列明。[Guha–Khuller 作者版](https://www.cs.umd.edu/users/samir/grant/gk98.ps)；[Byrka–Aardal 作者版](https://arxiv.org/pdf/cs/0703010)

## 有限設施數的增廣餘量

- Guha 與 Khuller 的 1998 年 SODA 版本定理 4.1 先寫出服務成本差額 \(D_i=C_i-C^*\) 的單步乘法界 \(D_{i+1}\leq D_i(1-\Delta F_i/F^*)\)，接著逐步上界為指數，並處理最後一步跨過比較門檻的情形。期刊版本於 1999 年發表。[作者會議版](https://www.cs.umd.edu/users/samir/grant/gk98.ps)；[期刊 DOI](https://doi.org/10.1006/jagm.1998.0993)
- Charikar 與 Guha 的 1999 年 FOCS 延伸版 §4.2，引理 4.2，印刷頁 15–16，允許任意分數比較解。其證明明寫出有限和 \(\sum_{i=1}^{k}(1-D_i/D_{i-1})\) 並逐項放寬為對數，另指出每個設施最多新增一次。2005 年期刊版及 Vygen 在 2005 年的講義引理 4.6 可供對讀。[作者會議版](https://theory.stanford.edu/~moses/papers/improvedkmed.ps)；[期刊 DOI](https://doi.org/10.1137/S0097539701398594)；[Vygen，§4.3](https://www.dm.uni-bonn.de/~vygen/files/fl.pdf)
- Swamy 與 Shmoys 於 2008 年發表的引理 6.4、6.5 在容錯選址脈絡下允許分數比較解，給出開設成本配比增加 \(\ln\delta\) 的連續式。Byrka 與 Aardal 的 2007 年預印本引理 2.1 亦給出同一配比公式。[Swamy–Shmoys，頁 51:22–23](https://people.orie.cornell.edu/shmoys/pdf/SwamyShmoys08.pdf)、[Byrka–Aardal](https://arxiv.org/pdf/cs/0703010)
- Mahdian、Ye 與 Zhang 的 §2、式 (6) 早已考察先選定的有限尺度序列，藉顧客支付額建立 factor-revealing LP，得到 \(1.52\)。Hang Luo 的 2026 年 11 月 13 日預印本在附錄 C 引理 C.3 先寫出有限差分，然後積分，式 (23) 的開設費係數仍採對數。[Mahdian–Ye–Zhang](https://web.stanford.edu/~yyye/myz-final.pdf)；[Luo](https://arxiv.org/html/2611.18262v1)
- 相近的有限乘積論法也出現在 Khuller、Moss 與 Naor 於 1999 年發表的預算最大覆蓋問題。引理 2 與定理 3 用有限乘積，在項相等處極值，最後放寬成含 \(1/e\) 的界。[作者版](https://www.cs.umd.edu/users/samir/grant/kmn97.ps)；[期刊 DOI](https://doi.org/10.1016/S0020-0190(99)00031-9)

由 Charikar–Guha 的有限和可直接重建目前考慮的係數。令 \(x=D_0/F^*>1\)，令跨門檻的末步在費用上界取 \(D_k=F^*\)。算術–幾何平均值不等式給出 \(\sum_{i=1}^{k}(1-D_i/D_{i-1})\leq k(1-x^{-1/k})\)。在 \(x>1\) 上，\(1+k(1-x^{-1/k})-x/\delta\) 的極大值為 \((k+1)(1-\delta^{-1/(k+1)})\)，最大點為 \(x=\delta^{k/(k+1)}\)。代入 \(k\leq m\) 即得 \((m+1)(1-\delta^{-1/(m+1)})\)。這個係數適合表述為對經典離散引理的直接銳化；上述已查核文本給出的最終開設費上界為對數。

## 前向引用與檢索限制

以 OpenAlex 查詢 上述預印本記錄的直接引文，回傳 Buhai 等人的兩篇預印本與 Byrka 等人的首版，共三筆。Byrka 等人的記錄在查核時顯示零筆直接引用。查這三筆的下一層直接引文，另外見到 Kaplan 與 Naori 的 \(k\)-median++ 論文，該文討論 \(D^\ell\) 抽樣與線上隨機選址。另人工檢視 10 月 1 日至 11 月 28 日 OpenAlex 標題含 facility location 的 51 筆命中，包括公平、精確配額、次模、線上及容量受限變體。[該預印本的直接引文查詢](https://api.openalex.org/works?filter=cites:W7225007627&select=id,display_name,doi,publication_date,cited_by_count)；[Byrka 記錄](https://openalex.org/W7223326984)；[Buhai I](https://arxiv.org/abs/2610.18144)；[Buhai II](https://arxiv.org/abs/2610.17172)；[Kaplan–Naori](https://arxiv.org/abs/2611.18544)

這次檢索找到明載 \(\rho+\varepsilon\) 的任意開設費 UFL 陳述，以及早期有限和。以上來源中未找到明訂單一多項式時間演算法在一般輸入取到 \(\rho\) 的證明，也未找到將上述 \(m\) 依賴係數明列為一般 UFL 定理的來源。資料庫的引用延遲、社群貼文的精度量詞及未公開工作均限制優先權判斷。
